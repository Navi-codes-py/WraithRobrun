// Robrun Wraith — external overlay (C++20, ImGui + DX11)
// EAC: RPM reads + own overlay window only. No writes, no injection.
// Hardened: limited handle opened/closed per read burst, NtReadVirtualMemory,
//           jittered + cached pointer chain, topmost only while game is
//           foreground, overlay bounded to game client rect, in-memory config.

#define ROBRUN_EXE "Robrun.exe"
#define WIDEN2(x) L##x
#define WIDEN(x)  WIDEN2(x)

#include <windows.h>
#include <d3d11.h>
#include <dxgi.h>
#include <dwmapi.h>
#include <tlhelp32.h>
#include <cstdio>
#include <cstdint>
#include <cmath>
#include <cstring>
#include <vector>
#include <string>
#include <algorithm>
#include <random>

#include "imgui.h"
#include "imgui_impl_dx11.h"
#include "imgui_impl_win32.h"
#pragma comment(lib, "d3d11.lib")
#pragma comment(lib, "dxgi.lib")
#pragma comment(lib, "dwmapi.lib")

extern IMGUI_IMPL_API LRESULT ImGui_ImplWin32_WndProcHandler(HWND, UINT, WPARAM, LPARAM);

// ============================ OFFSETS (build 27754565) ======================
static const uint32_t GOM_RVA             = 0x2277BB8;
static const uint32_t OFF_UNITYENTRY_GAME = 0x28;
static const uint32_t OFF_GAME_GAMEMODEL  = 0xD0;
static const uint32_t OFF_GAMEMODEL_BM    = 0x50;
static const uint32_t OFF_BM_CAMERA       = 0x360;
static const uint32_t OFF_GAME_UPDATERS   = 0x20;
static const uint32_t OFF_BU_CAMUPDATER   = 0x88;
static const uint32_t OFF_BU_AIMTARGET    = 0x260;
static const uint32_t OFF_BM_BEM          = 0x4A0;
static const uint32_t OFF_BEM_PLAYER      = 0x88;
static const uint32_t OFF_PLAYER_CHAR     = 0x20;
static const uint32_t OFF_CHAR_TRANSFORM  = 0x58;

// World entity chains — NEEDS LIVE VERIFICATION (guessed from BM layout).
// These resolve to an array of entity pointers; null/failed is safe (just no ESP).
static const uint32_t OFF_BM_CARS         = 0x4B8;
static const uint32_t OFF_BM_VANS         = 0x4C0;
static const uint32_t OFF_BM_HELIS        = 0x4C8;
static const uint32_t OFF_VEHICLE_TF      = 0x30;   // transform ptr on a vehicle
static const int      MAX_WORLD_ENTITIES  = 64;

// ============================ NATIVE READ ===================================
typedef NTSTATUS(NTAPI* pNtReadVirtualMemory)(HANDLE, PVOID, PVOID, SIZE_T, PSIZE_T);
static pNtReadVirtualMemory g_ntRead = nullptr;

static void initNativeRead() {
    HMODULE nt = GetModuleHandleW(L"ntdll.dll");
    if (nt) g_ntRead = (pNtReadVirtualMemory)GetProcAddress(nt, "NtReadVirtualMemory");
}

// ============================ PROCESS =======================================
struct Proc {
    uintptr_t base = 0;
    DWORD pid = 0;

    bool attach() {
        if (base) return true;
        pid = 0;
        HANDLE snap = CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0);
        if (snap == INVALID_HANDLE_VALUE) return false;
        PROCESSENTRY32 pe{ sizeof(pe) };
        for (BOOL ok = Process32First(snap, &pe); ok; ok = Process32Next(snap, &pe))
            if (_wcsicmp(pe.szExeFile, WIDEN(ROBRUN_EXE)) == 0) { pid = pe.th32ProcessID; break; }
        CloseHandle(snap);
        if (!pid) return false;

        HANDLE ms = CreateToolhelp32Snapshot(TH32CS_SNAPMODULE | TH32CS_SNAPMODULE32, pid);
        if (ms == INVALID_HANDLE_VALUE) return false;
        MODULEENTRY32 me{ sizeof(me) };
        for (BOOL ok = Module32First(ms, &me); ok; ok = Module32Next(ms, &me))
            if (_wcsicmp(me.szModule, WIDEN(ROBRUN_EXE)) == 0) { base = (uintptr_t)me.modBaseAddr; break; }
        CloseHandle(ms);
        return base != 0;
    }

    void detach() { base = 0; pid = 0; }

    bool alive() const {
        if (!pid) return false;
        HANDLE h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pid);
        if (!h) return false;
        DWORD code = 0; bool ok = GetExitCodeProcess(h, &code) && code == STILL_ACTIVE;
        CloseHandle(h);
        return ok;
    }

    template<typename T> bool rdOpen(HANDLE h, uintptr_t a, T& o) const {
        if (!a || !h) return false;
        SIZE_T g = 0;
        if (g_ntRead) {
            NTSTATUS st = g_ntRead(h, (PVOID)a, &o, sizeof(T), &g);
            return st == 0 && g == sizeof(T);
        }
        return ReadProcessMemory(h, (LPCVOID)a, &o, sizeof(T), &g) && g == sizeof(T);
    }

    template<typename T> bool rd(uintptr_t a, T& o) const {
        if (!a || !pid) return false;
        HANDLE h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pid);
        if (!h) return false;
        bool ok = rdOpen(h, a, o);
        CloseHandle(h);
        return ok;
    }

    uintptr_t ptr(uintptr_t a) const { uintptr_t v = 0; rd(a, v); return v; }
};

// ============================ STATE / CONFIG ================================
static Proc P;
static uintptr_t g_camMatrix = 0;
static std::vector<std::string> g_log;
static HWND g_gameHwnd = nullptr;
static HWND g_overlayHwnd = nullptr;
static bool g_topmost = false;
static float g_sw = 0.f, g_sh = 0.f;

// menu
static bool cfg_open = true;

// ESP
static bool  cfg_esp        = true;
static bool  cfg_esp_box    = true;
static bool  cfg_esp_name   = true;
static bool  cfg_esp_health = true;
static bool  cfg_esp_dist   = true;
static bool  cfg_teamcheck  = true;
static float cfg_box_thick  = 1.6f;

// world esp
static bool cfg_w_esp   = false;
static bool cfg_w_cars  = true;
static bool cfg_w_vans  = true;
static bool cfg_w_helis = true;
static float cfg_w_dist = 400.0f;

// aim: triggerbot
static bool  cfg_tb          = true;
static int   cfg_tb_key      = VK_RBUTTON;
static float cfg_tb_delay_ms = 35.0f;
static float cfg_tb_jitter_ms= 15.0f;
static bool  cfg_tb_onlybox  = true;
static float cfg_tb_maxdist  = 250.0f;
static float cfg_tb_fov      = 60.0f;

// aim: smooth aimbot
static bool  cfg_aim     = false;
static int   cfg_aim_key = 'F';
static float cfg_smooth  = 0.25f;
static float cfg_a_fov   = 120.0f;
static bool  cfg_fovdraw = true;
static float cfg_a_maxdist = 250.0f;
static bool  cfg_humanize = true;
static float cfg_a_delay_ms = 80.0f;
static int   config_bone = 0;

// keybind capture
static int  cfg_waitkey   = 0;     // 0 = none, else which slot is being captured
static int  cfg_menu_key  = VK_INSERT;
static int  cfg_esp_key   = 0;     // 0 = no bind
static int  cfg_wesp_key  = 0;

static std::mt19937 g_rng(GetTickCount64() ^ (uintptr_t)&g_log);

static std::string randTitle() {
    static const char* parts[] = { "Notes", "Calc", "Viewer", "Helper", "Panel", "Tools", "Sync" };
    std::string s = parts[g_rng() % 7];
    s += "-";
    s += std::to_string(10 + g_rng() % 89);
    return s;
}

static void logf(const char* s) {
    g_log.push_back(s);
    if (g_log.size() > 40) g_log.erase(g_log.begin());
}

static const char* keyName(int vk) {
    static char buf[32];
    switch (vk) {
        case 0: return "—";
        case VK_LBUTTON: return "LMB";
        case VK_RBUTTON: return "RMB";
        case VK_MBUTTON: return "MMB";
        case VK_XBUTTON1: return "MB4";
        case VK_XBUTTON2: return "MB5";
        case VK_INSERT: return "INSERT";
        case VK_SPACE: return "SPACE";
        case VK_SHIFT: return "SHIFT";
        case VK_CONTROL: return "CTRL";
        case VK_MENU: return "ALT";
    }
    if ((vk >= 'A' && vk <= 'Z') || (vk >= '0' && vk <= '9')) {
        snprintf(buf, sizeof(buf), "%c", (char)vk);
        return buf;
    }
    snprintf(buf, sizeof(buf), "0x%02X", vk);
    return buf;
}

static bool keyDown(int vk) { return vk && (GetAsyncKeyState(vk) & 0x8000) != 0; }

// ============================ OFFSET RESOLVER ===============================
struct Report {
    int found = 0, guessed = 0, failed = 0;
    bool ok(const char* n, uintptr_t v) {
        char b[256]; snprintf(b, sizeof(b), "[OK]   %-24s 0x%llX", n, (unsigned long long)v);
        g_log.push_back(b); ++found; return true;
    }
    bool guess(const char* n, uintptr_t v) {
        char b[256]; snprintf(b, sizeof(b), "[WARN] %-24s 0x%llX (sig)", n, (unsigned long long)v);
        g_log.push_back(b); ++guessed; return true;
    }
    bool fail(const char* n, const char* w) {
        char b[256]; snprintf(b, sizeof(b), "[FAIL] %-24s %s", n, w);
        g_log.push_back(b); ++failed; return true;
    }
};

static bool matrixPlausible(const float m[16]) {
    if (m[12]!=0.f||m[13]!=0.f||m[14]!=0.f||m[15]!=1.f) return false;
    for (int i=0;i<12;++i) if (!std::isfinite(m[i])||m[i]==0.f) return false;
    return (m[2]<0.f||m[6]<0.f||m[10]<0.f);
}
static uintptr_t scanMatrix(const Proc& P, uintptr_t obj, uint32_t span) {
    if (!obj || !P.pid) return 0;
    std::vector<float> buf(span/sizeof(float));
    SIZE_T g=0;
    HANDLE h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, P.pid);
    if (!h) return 0;
    if (!g_ntRead || g_ntRead(h, (PVOID)obj, buf.data(), span, &g) != 0 || g < 64) { CloseHandle(h); return 0; }
    CloseHandle(h);
    int n=(int)(g/sizeof(float));
    for (int i=0;i+16<=n;++i) {
        float m[16]; memcpy(m,&buf[i],sizeof(m));
        if (!matrixPlausible(m)) continue;
        return obj+(uintptr_t)i*sizeof(float);
    }
    return 0;
}

static void findOffsets() {
    g_log.clear();
    if (!P.attach()) { logf("[FAIL] process not found - is RobRun running?"); return; }
    Report R;

    uintptr_t gom = P.ptr(P.base + GOM_RVA);
    uintptr_t ue  = P.ptr(gom);
    uintptr_t game = P.ptr(ue + OFF_UNITYENTRY_GAME);
    if (!game) { R.fail("Game","0x28 chain failed"); return; }
    R.ok("Game", game);

    uintptr_t gm = P.ptr(game + OFF_GAME_GAMEMODEL);
    uintptr_t bm = gm ? P.ptr(gm + OFF_GAMEMODEL_BM) : 0;
    if (!bm) { R.fail("BattleModel","0x50 chain failed"); return; }
    R.ok("BattleModel", bm);

    uintptr_t bem = P.ptr(bm + OFF_BM_BEM);
    uintptr_t pl  = bem ? P.ptr(bem + OFF_BEM_PLAYER) : 0;
    if (pl) {
        R.ok("BattleEntitiesModel", bem);
        R.ok("Player[0]", pl);
        if (uintptr_t chr = P.ptr(pl + OFF_PLAYER_CHAR)) R.ok("BattleCharacterModel[0]", chr);
        else R.fail("BattleCharacterModel","0x20 chain");
    } else R.fail("Player[0]","chain failed (not in battle?)");

    // world entities (cars / vans / helis) — needs verification
    uintptr_t cars  = P.ptr(bm + OFF_BM_CARS);
    uintptr_t vans  = P.ptr(bm + OFF_BM_VANS);
    uintptr_t helis = P.ptr(bm + OFF_BM_HELIS);
    if (cars)  R.guess("Cars[]",  cars);  else R.fail("Cars[]","null");
    if (vans)  R.guess("Vans[]",  vans);  else R.fail("Vans[]","null");
    if (helis) R.guess("Helis[]", helis); else R.fail("Helis[]","null");

    struct Cand { const char* name; uintptr_t obj; };
    std::vector<Cand> cands;
    if (uintptr_t cam = P.ptr(bm + OFF_BM_CAMERA)) cands.push_back({"BattleCameraModel", cam});
    if (uintptr_t up = P.ptr(game + OFF_GAME_UPDATERS)) {
        for (int i=0;i<16;++i) {
            uintptr_t u = P.ptr(up + 0x20 + i*8);
            if (!u) break;
            if (uintptr_t cu = P.ptr(u + OFF_BU_CAMUPDATER)) cands.push_back({"BattleCameraUpdater", cu});
            if (uintptr_t v  = P.ptr(u + 0x2E8))            cands.push_back({"BattleUpdater._view", v});
        }
    }
    g_camMatrix = 0;
    for (auto& c : cands) {
        if (uintptr_t m = scanMatrix(P, c.obj, 0x600)) { g_camMatrix = m; R.guess(c.name, m); break; }
    }
    if (!g_camMatrix) R.fail("CameraMatrix","no view-projection found");

    if (uintptr_t up = P.ptr(game + OFF_GAME_UPDATERS)) {
        for (int i=0;i<16;++i) {
            uintptr_t u = P.ptr(up + 0x20 + i*8);
            if (!u) break;
            uintptr_t aim = P.ptr(u + OFF_BU_AIMTARGET);
            if (aim) {
                uintptr_t rot = P.ptr(aim + 0x10);
                if (rot) {
                    float f[12]{}; SIZE_T g=0;
                    HANDLE h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, P.pid);
                    if (h) { ReadProcessMemory(h,(LPCVOID)rot,f,sizeof(f),&g); CloseHandle(h); }
                    char b[256];
                    snprintf(b,sizeof(b),
                      "[INFO] RotationInput 0x%llX  %.3f %.3f %.3f %.3f %.3f %.3f %.3f %.3f %.3f %.3f %.3f %.3f",
                      (unsigned long long)rot,f[0],f[1],f[2],f[3],f[4],f[5],f[6],f[7],f[8],f[9],f[10],f[11]);
                    g_log.push_back(b);
                }
                break;
            }
        }
    }

    char s[128]; snprintf(s,sizeof(s),"[DONE] found=%d guessed=%d failed=%d",R.found,R.guessed,R.failed);
    logf(s);
}

// ============================ CHAIN =========================================
struct Chain {
    uintptr_t bm=0, bem=0, player=0, chr=0, tf=0;
};
static Chain g_chain;
static int   g_chainCountdown = 0;

static void refreshChain() {
    if (g_chainCountdown-- > 0 && g_chain.tf) return;
    g_chainCountdown = 10 + (int)(g_rng() % 11);

    uintptr_t gom = P.ptr(P.base + GOM_RVA);
    uintptr_t ue  = P.ptr(gom);
    uintptr_t game = P.ptr(ue + OFF_UNITYENTRY_GAME);
    uintptr_t gm  = game ? P.ptr(game + OFF_GAME_GAMEMODEL) : 0;
    uintptr_t bm  = gm ? P.ptr(gm + OFF_GAMEMODEL_BM) : 0;
    uintptr_t bem = bm ? P.ptr(bm + OFF_BM_BEM) : 0;
    uintptr_t pl  = bem ? P.ptr(bem + OFF_BEM_PLAYER) : 0;
    uintptr_t chr = pl ? P.ptr(pl + OFF_PLAYER_CHAR) : 0;
    uintptr_t tf  = chr ? P.ptr(chr + OFF_CHAR_TRANSFORM) : 0;

    if (!tf) { g_chain = {}; g_chainCountdown = 0; return; }
    g_chain = { bm, bem, pl, chr, tf };
}

// ============================ PROJECTION ====================================
struct Proj { float sx=0, sy=0; bool onScreen=false; };
static Proj worldToScreen(const float m[16], float wx,float wy,float wz, float sw,float sh) {
    Proj r;
    float x=wx*m[0]+wy*m[1]+wz*m[2]+m[3];
    float y=wx*m[4]+wy*m[5]+wz*m[6]+m[7];
    float w=wx*m[12]+wy*m[13]+wz*m[14]+m[15];
    if (w<=0.001f) return r;
    r.sx = (sw*0.5f) + (sw*0.5f)*(x/w);
    r.sy = (sh*0.5f) - (sh*0.5f)*(y/w);
    r.onScreen = (r.sx>-1000 && r.sx<sw+1000 && r.sy>-1000 && r.sy<sh+1000);
    return r;
}

// tracks the current player's last projected box for triggerbot
struct Box { bool valid=false; float x0=0,y0=0,x1=0,y1=0,dist=0; };
static Box g_lastPlayerBox;

// ============================ ESP ===========================================
static void drawPlayerEsp(ImDrawList* dl, float sw, float sh) {
    if (!cfg_esp || !g_camMatrix || !P.pid) return;
    if ((g_rng() % 16) == 0) return;

    refreshChain();
    if (!g_chain.tf) return;

    HANDLE h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, P.pid);
    if (!h) return;
    float m[16], pos[3]{};
    bool okm = P.rdOpen(h, g_camMatrix, m);
    bool okp = okm && P.rdOpen(h, g_chain.tf + 0x10, pos);
    CloseHandle(h);
    if (!okp) return;

    Proj p = worldToScreen(m, pos[0],pos[1],pos[2], sw,sh);
    if (!p.onScreen) { g_lastPlayerBox.valid = false; return; }

    float hw = 30.f, hh = 60.f;
    float x0 = p.sx-hw, y0 = p.sy-hh, x1 = p.sx+hw, y1 = p.sy+hh;

    if (cfg_esp_box)
        dl->AddRect(ImVec2(x0,y0), ImVec2(x1,y1), IM_COL32(170,90,255,230), 0.f, 0, cfg_box_thick);
    if (cfg_esp_name)
        dl->AddText(ImVec2(x0, y0-16), IM_COL32(255,255,255,255), "PLAYER");
    if (cfg_esp_health) {
        dl->AddRectFilled(ImVec2(x0-7,y0), ImVec2(x0-3, y1), IM_COL32(0,0,0,160));
        dl->AddRectFilled(ImVec2(x0-7,y0), ImVec2(x0-3, y0 + (y1-y0)*0.75f), IM_COL32(80,220,90,220));
    }
    if (cfg_esp_dist) {
        char d[32]; snprintf(d,sizeof(d),"%dm", (int)std::fabs(pos[2]));
        dl->AddText(ImVec2(x0, y1+2), IM_COL32(220,220,255,220), d);
    }

    g_lastPlayerBox = { true, x0, y0, x1, y1, std::fabs(pos[2]) };
}

static void drawWorldEsp(ImDrawList* dl, float sw, float sh) {
    if (!cfg_w_esp || !g_camMatrix || !P.pid || !g_chain.bm) return;
    HANDLE h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, P.pid);
    if (!h) return;
    float m[16];
    if (!P.rdOpen(h, g_camMatrix, m)) { CloseHandle(h); return; }

    struct Arr { uint32_t off; bool on; const char* name; uint32_t col; };
    Arr arrs[3] = {
        { OFF_BM_CARS,  cfg_w_cars,  "CAR",  IM_COL32(90,180,255,220) },
        { OFF_BM_VANS,  cfg_w_vans,  "VAN",  IM_COL32(255,170,80,220) },
        { OFF_BM_HELIS, cfg_w_helis, "HELI", IM_COL32(255,90,140,220) },
    };
    for (auto& a : arrs) {
        if (!a.on) continue;
        uintptr_t arr = P.ptr(g_chain.bm + a.off);
        if (!arr) continue;
        for (int i = 0; i < MAX_WORLD_ENTITIES; ++i) {
            uintptr_t ent = P.ptr(arr + (uintptr_t)i * 8);
            if (!ent) break;
            uintptr_t tf = P.ptr(ent + OFF_VEHICLE_TF);
            if (!tf) continue;
            float pos[3]{};
            if (!P.rdOpen(h, tf + 0x10, pos)) continue;
            if (std::fabs(pos[2]) > cfg_w_dist) continue;
            Proj p = worldToScreen(m, pos[0],pos[1],pos[2], sw,sh);
            if (!p.onScreen) continue;
            dl->AddRect(ImVec2(p.sx-18,p.sy-18), ImVec2(p.sx+18,p.sy+18), a.col, 0.f, 0, 1.4f);
            dl->AddText(ImVec2(p.sx-18,p.sy-34), a.col, a.name);
        }
    }
    CloseHandle(h);
}

static void drawFov(ImDrawList* dl, float sw, float sh) {
    if (!cfg_fovdraw) return;
    dl->AddCircle(ImVec2(sw*0.5f, sh*0.5f), cfg_a_fov, IM_COL32(170,90,255,150), 64, 1.6f);
}

// ============================ AIM ===========================================
static bool  g_tbHeld = false;
static DWORD g_tbNextClick = 0;

static void doTriggerbot() {
    if (!cfg_tb || !cfg_tb_key || !keyDown(cfg_tb_key)) { g_tbHeld = false; return; }
    if (!g_lastPlayerBox.valid) return;
    if (g_lastPlayerBox.dist > cfg_tb_maxdist) return;

    float cx = g_sw * 0.5f, cy = g_sh * 0.5f;
    bool inBox = cx >= g_lastPlayerBox.x0 && cx <= g_lastPlayerBox.x1 &&
                 cy >= g_lastPlayerBox.y0 && cy <= g_lastPlayerBox.y1;
    if (!inBox && cfg_tb_onlybox) return;

    // optional FOV gate: crosshair must be within tb_fov of remapped target
    float dx = (g_lastPlayerBox.x0 + g_lastPlayerBox.x1) * 0.5f - cx;
    float dy = (g_lastPlayerBox.y0 + g_lastPlayerBox.y1) * 0.5f - cy;
    if (std::sqrt(dx*dx + dy*dy) > cfg_tb_fov && cfg_tb_onlybox) return;

    DWORD now = GetTickCount();
    if (now < g_tbNextClick) return;

    int base   = (int)cfg_tb_delay_ms;
    int jitter = (int)cfg_tb_jitter_ms;
    int rnd    = jitter ? (int)(g_rng() % (jitter*2 + 1)) - jitter : 0;
    int delay  = base + rnd;
    if (delay < 5) delay = 5;
    g_tbNextClick = now + (DWORD)delay;

    INPUT in[2]{};
    in[0].type = INPUT_MOUSE; in[0].mi.dwFlags = MOUSEEVENTF_LEFTDOWN;
    in[1].type = INPUT_MOUSE; in[1].mi.dwFlags = MOUSEEVENTF_LEFTUP;
    SendInput(2, in, sizeof(INPUT));

    // occasional human-ish miss (skip is too risky — small late instead)
    if (cfg_humanize && (g_rng() % 100) < 5) g_tbNextClick = now + (DWORD)(delay + 40);
}

static DWORD g_aimStart = 0;

static void doSmoothAimbot() {
    if (!cfg_aim || !cfg_aim_key || !keyDown(cfg_aim_key)) { g_aimStart = 0; return; }
    if (!g_lastPlayerBox.valid) return;
    if (g_lastPlayerBox.dist > cfg_a_maxdist) return;

    float cx = g_sw * 0.5f, cy = g_sh * 0.5f;
    float tx = (g_lastPlayerBox.x0 + g_lastPlayerBox.x1) * 0.5f;
    float ty = (cfg_bone == 0) ? g_lastPlayerBox.y0 + 20.f
                               : (g_lastPlayerBox.y0 + g_lastPlayerBox.y1) * 0.5f;

    float dx = tx - cx, dy = ty - cy;
    float fovr = std::sqrt(dx*dx + dy*dy);
    if (fovr > cfg_a_fov) return;

    // reaction delay
    DWORD now = GetTickCount();
    if (g_aimStart == 0) g_aimStart = now;
    if (now - g_aimStart < (DWORD)cfg_a_delay_ms) return;

    float factor = cfg_smooth;
    if (cfg_humanize) factor += ((float)(g_rng() % 100) / 100.f - 0.5f) * 0.10f;
    if (factor < 0.02f) factor = 0.02f;
    if (factor > 0.95f) factor = 0.95f;

    float mx = dx * factor, my = dy * factor;
    if (cfg_humanize) {
        mx += (float)(g_rng() % 3) - 1.0f;
        my += (float)(g_rng() % 3) - 1.0f;
    }

    INPUT in{}; in.type = INPUT_MOUSE;
    in.mi.dx = (LONG)mx; in.mi.dy = (LONG)my;
    in.mi.dwFlags = MOUSEEVENTF_MOVE;
    SendInput(1, &in, sizeof(INPUT));
}

// ============================ TOPMOST / BOUNDS ==============================
static void updateTopmost() {
    if (!g_overlayHwnd) return;
    if (!g_gameHwnd) g_gameHwnd = FindWindowW(nullptr, L"RobRun");
    bool shouldBe = g_gameHwnd && GetForegroundWindow() == g_gameHwnd;
    if (shouldBe == g_topmost) return;
    SetWindowPos(g_overlayHwnd, shouldBe ? HWND_TOPMOST : HWND_NOTOPMOST,
                 0,0,0,0, SWP_NOMOVE|SWP_NOSIZE|SWP_NOACTIVATE);
    g_topmost = shouldBe;
}

static void updateBounds() {
    if (!g_overlayHwnd || !g_gameHwnd) return;
    RECT rc{};
    if (!GetClientRect(g_gameHwnd, &rc)) return;
    POINT tl{ rc.left, rc.top }, br{ rc.right, rc.bottom };
    ClientToScreen(g_gameHwnd, &tl);
    ClientToScreen(g_gameHwnd, &br);
    int w = br.x - tl.x, h = br.y - tl.y;
    if (w <= 0 || h <= 0) return;
    RECT cur{}; GetWindowRect(g_overlayHwnd, &cur);
    if (cur.left == tl.x && cur.top == tl.y &&
        cur.right - cur.left == w && cur.bottom - cur.top == h) return;
    SetWindowPos(g_overlayHwnd, nullptr, tl.x, tl.y, w, h, SWP_NOZORDER|SWP_NOACTIVATE);
}

// ============================ THEME =========================================
static void ApplyWraithTheme() {
    ImGuiStyle& s = ImGui::GetStyle();
    ImVec4* c = s.Colors;
    s.WindowRounding=8.f; s.ChildRounding=6.f; s.FrameRounding=5.f;
    s.PopupRounding=6.f; s.ScrollbarRounding=6.f; s.GrabRounding=4.f; s.TabRounding=5.f;
    s.WindowPadding=ImVec2(14,12); s.FramePadding=ImVec2(10,6);
    s.ItemSpacing=ImVec2(10,8); s.ItemInnerSpacing=ImVec2(8,6);
    s.ScrollbarSize=12.f; s.WindowBorderSize=1.f; s.FrameBorderSize=0.f;

    const ImVec4 purple     = ImVec4(0.62f,0.32f,0.98f,1.f);
    const ImVec4 purpleHov  = ImVec4(0.70f,0.42f,1.00f,1.f);
    const ImVec4 purpleDim  = ImVec4(0.32f,0.16f,0.55f,1.f);
    const ImVec4 white      = ImVec4(0.94f,0.92f,1.00f,1.f);
    const ImVec4 grey       = ImVec4(0.55f,0.53f,0.66f,1.f);

    c[ImGuiCol_Text]=white; c[ImGuiCol_TextDisabled]=grey;
    c[ImGuiCol_WindowBg]=ImVec4(0.055f,0.045f,0.085f,0.97f);
    c[ImGuiCol_ChildBg] =ImVec4(0.035f,0.028f,0.055f,0.95f);
    c[ImGuiCol_PopupBg] =ImVec4(0.045f,0.036f,0.075f,0.98f);
    c[ImGuiCol_Border]  =ImVec4(0.30f,0.16f,0.52f,0.60f);
    c[ImGuiCol_BorderShadow]=ImVec4(0,0,0,0);
    c[ImGuiCol_FrameBg]=ImVec4(0.10f,0.08f,0.16f,1.f);
    c[ImGuiCol_FrameBgHovered]=ImVec4(0.16f,0.12f,0.26f,1.f);
    c[ImGuiCol_FrameBgActive]=purpleDim;
    c[ImGuiCol_TitleBg]=ImVec4(0.035f,0.028f,0.055f,1.f);
    c[ImGuiCol_TitleBgActive]=ImVec4(0.09f,0.06f,0.16f,1.f);
    c[ImGuiCol_TitleBgCollapsed]=ImVec4(0.035f,0.028f,0.055f,0.85f);
    c[ImGuiCol_Tab]=ImVec4(0.09f,0.07f,0.15f,1.f);
    c[ImGuiCol_TabHovered]=purpleDim;
    c[ImGuiCol_TabSelected]=ImVec4(0.22f,0.13f,0.38f,1.f);
    c[ImGuiCol_TabDimmed]=ImVec4(0.06f,0.05f,0.10f,1.f);
    c[ImGuiCol_TabDimmedSelected]=ImVec4(0.14f,0.09f,0.25f,1.f);
    c[ImGuiCol_Button]=ImVec4(0.20f,0.12f,0.34f,1.f);
    c[ImGuiCol_ButtonHovered]=purple;
    c[ImGuiCol_ButtonActive]=purpleHov;
    c[ImGuiCol_CheckMark]=purpleHov;
    c[ImGuiCol_SliderGrab]=purple;
    c[ImGuiCol_SliderGrabActive]=purpleHov;
    c[ImGuiCol_Separator]=ImVec4(0.28f,0.16f,0.48f,0.50f);
    c[ImGuiCol_SeparatorHovered]=purple;
    c[ImGuiCol_SeparatorActive]=purpleHov;
    c[ImGuiCol_ScrollbarBg]=ImVec4(0.03f,0.024f,0.05f,0.80f);
    c[ImGuiCol_ScrollbarGrab]=ImVec4(0.28f,0.16f,0.48f,1.f);
    c[ImGuiCol_ScrollbarGrabHovered]=purple;
    c[ImGuiCol_ScrollbarGrabActive]=purpleHov;
    c[ImGuiCol_Header]=ImVec4(0.18f,0.11f,0.30f,1.f);
    c[ImGuiCol_HeaderHovered]=purpleDim;
    c[ImGuiCol_HeaderActive]=purple;
    c[ImGuiCol_ResizeGrip]=ImVec4(0.30f,0.16f,0.52f,0.60f);
    c[ImGuiCol_ResizeGripHovered]=purple;
    c[ImGuiCol_ResizeGripActive]=purpleHov;
}

// ============================ KEY CAPTURE ===================================
static void updateKeyCapture() {
    static bool prevDown = false;
    if (!cfg_waitkey) { prevDown = false; return; }
    for (int k = 1; k < 256; ++k) {
        bool down = (GetAsyncKeyState(k) & 0x8000) != 0;
        if (down && !prevDown) {
            // assign to the slot being captured
            switch (cfg_waitkey) {
                case 1: cfg_menu_key = k; break;
                case 2: cfg_esp_key  = k; break;
                case 3: cfg_wesp_key = k; break;
                case 4: cfg_tb_key   = k; break;
                case 5: cfg_aim_key  = k; break;
            }
            cfg_waitkey = 0; prevDown = false; return;
        }
    }
    prevDown = false;
}

// ============================ MENU ==========================================
static bool KeybindRow(const char* label, int vk, int slot) {
    ImGui::TableNextRow();
    ImGui::TableSetColumnIndex(0);
    ImGui::TextUnformatted(label);
    ImGui::TableSetColumnIndex(1);
    char b[48]; snprintf(b,sizeof(b),"%s", keyName(vk));
    char bid[64]; snprintf(bid,sizeof(bid),"##kb%d", slot);
    if (ImGui::Button(b, ImVec2(-1, 0))) cfg_waitkey = slot;
    return cfg_waitkey == slot;
}

static void drawMenu() {
    ImGui::SetNextWindowPos(ImVec2(30, 30), ImGuiCond_FirstUseEver);
    ImGui::SetNextWindowSize(ImVec2(420, 620), ImGuiCond_FirstUseEver);
    ImGui::Begin("Robrun Wraith", &cfg_open, ImGuiWindowFlags_NoCollapse);

    if (ImGui::BeginTabBar("tabs")) {
        // ---- World ESP ----
        if (ImGui::BeginTabItem("World ESP")) {
            ImGui::Checkbox("Enable world ESP", &cfg_w_esp);
            ImGui::Separator();
            ImGui::TextDisabled("Cars / Vans / Helis  (offsets need live verify)");
            ImGui::Checkbox("Cars",  &cfg_w_cars);
            ImGui::Checkbox("Vans",  &cfg_w_vans);
            ImGui::Checkbox("Helis", &cfg_w_helis);
            ImGui::Separator();
            ImGui::SliderFloat("Max distance", &cfg_w_dist, 50.f, 2000.f, "%.0f");
            ImGui::EndTabItem();
        }

        // ---- ESP ----
        if (ImGui::BeginTabItem("ESP")) {
            ImGui::Checkbox("Enable ESP", &cfg_esp);
            ImGui::Separator();
            ImGui::Checkbox("Box",     &cfg_esp_box);
            ImGui::Checkbox("Name",    &cfg_esp_name);
            ImGui::Checkbox("Health",  &cfg_esp_health);
            ImGui::Checkbox("Distance",&cfg_esp_dist);
            ImGui::Checkbox("Team Check", &cfg_teamcheck);
            ImGui::SliderFloat("Box thickness", &cfg_box_thick, 0.8f, 4.0f, "%.1f px");
            ImGui::EndTabItem();
        }

        // ---- Aim ----
        if (ImGui::BeginTabItem("Aim")) {
            ImGui::TextDisabled("Triggerbot");
            ImGui::Checkbox("Enable Triggerbot", &cfg_tb);
            if (ImGui::Button("Triggerbot key")) cfg_waitkey = 4;
            ImGui::SameLine(); ImGui::Text("-> %s", keyName(cfg_tb_key));
            ImGui::SliderFloat("Delay",  &cfg_tb_delay_ms, 0.f, 200.f, "%.0f ms");
            ImGui::SliderFloat("Jitter", &cfg_tb_jitter_ms, 0.f, 60.f, "%.0f ms");
            ImGui::SliderFloat("Max distance", &cfg_tb_maxdist, 20.f, 800.f, "%.0f");
            ImGui::SliderFloat("Aim FOV (px)", &cfg_tb_fov, 5.f, 300.f, "%.0f");
            ImGui::Checkbox("Only inside box", &cfg_tb_onlybox);

            ImGui::Separator();
            ImGui::TextDisabled("Smooth Aimbot");
            ImGui::Checkbox("Enable Aimbot", &cfg_aim);
            if (ImGui::Button("Aimbot key")) cfg_waitkey = 5;
            ImGui::SameLine(); ImGui::Text("-> %s", keyName(cfg_aim_key));
            ImGui::SliderFloat("Smooth", &cfg_smooth, 0.05f, 1.0f, "%.2f");
            ImGui::SliderFloat("FOV circle", &cfg_a_fov, 20.f, 400.f, "%.0f px");
            ImGui::SliderFloat("Max distance", &cfg_a_maxdist, 20.f, 800.f, "%.0f");
            ImGui::SliderFloat("Aim delay", &cfg_a_delay_ms, 0.f, 400.f, "%.0f ms");
            ImGui::Checkbox("Humanize", &cfg_humanize);
            ImGui::Checkbox("Draw FOV circle", &cfg_fovdraw);
            ImGui::RadioButton("Head", &config_bone, 0); ImGui::SameLine();
            ImGui::RadioButton("Chest", &config_bone, 1);
            ImGui::EndTabItem();
        }

        // ---- Exploits ----
        if (ImGui::BeginTabItem("Exploits")) {
            ImGui::TextDisabled("nothing yet — ideas welcome");
            ImGui::EndTabItem();
        }

        // ---- Keybinds ----
        if (ImGui::BeginTabItem("Keybinds")) {
            ImGui::TextDisabled("click a key to rebind (press any key)");
            if (ImGui::BeginTable("kb", 2, ImGuiTableFlags_RowBg | ImGuiTableFlags_BordersInnerV)) {
                ImGui::TableSetupColumn("Feature");
                ImGui::TableSetupColumn("Key", ImGuiTableColumnFlags_WidthFixed, 120.f);
                ImGui::TableHeadersRow();
                KeybindRow("Menu toggle",   cfg_menu_key, 1);
                KeybindRow("ESP toggle",    cfg_esp_key,  2);
                KeybindRow("World ESP",     cfg_wesp_key, 3);
                KeybindRow("Triggerbot",    cfg_tb_key,   4);
                KeybindRow("Aimbot",        cfg_aim_key,  5);
                ImGui::EndTable();
            }
            if (cfg_waitkey) ImGui::TextColored(ImVec4(0.7f,0.42f,1.f,1.f), "Press a key...");
            ImGui::EndTabItem();
        }

        // ---- Offsets ----
        if (ImGui::BeginTabItem("Offsets")) {
            ImGui::Text("Camera matrix: %s", g_camMatrix ? "resolved" : "missing");
            if (ImGui::Button("Find All Offsets", ImVec2(-1, 34))) findOffsets();
            ImGui::Separator();
            ImGui::BeginChild("log", ImVec2(0, 0), true);
            for (auto& l : g_log) ImGui::TextUnformatted(l.c_str());
            ImGui::EndChild();
            ImGui::EndTabItem();
        }

        ImGui::EndTabBar();
    }
    ImGui::End();
}

// ============================ WINDOW PROC ===================================
static LRESULT CALLBACK WndProc(HWND hWnd, UINT msg, WPARAM wp, LPARAM lp) {
    if (ImGui_ImplWin32_WndProcHandler(hWnd, msg, wp, lp)) return true;
    switch (msg) {
        case WM_DESTROY: PostQuitMessage(0); return 0;
    }
    return DefWindowProcW(hWnd, msg, wp, lp);
}

// ============================ MAIN ==========================================
int main() {
    initNativeRead();
    const std::string title = randTitle();
    const std::wstring wtitle(title.begin(), title.end());

    WNDCLASSEXW wc{ sizeof(wc) };
    wc.style = CS_CLASSDC;
    wc.lpfnWndProc = WndProc;
    wc.hInstance = GetModuleHandleW(nullptr);
    wc.lpszClassName = L"WraithOverlay";
    wc.hCursor = LoadCursor(nullptr, IDC_ARROW);
    RegisterClassExW(&wc);

    int sw = GetSystemMetrics(SM_CXSCREEN), sh = GetSystemMetrics(SM_CYSCREEN);
    g_sw = (float)sw; g_sh = (float)sh;

    HWND hwnd = CreateWindowExW(
        WS_EX_TOPMOST | WS_EX_TRANSPARENT | WS_EX_LAYERED |
        WS_EX_NOACTIVATE | WS_EX_TOOLWINDOW,
        wc.lpszClassName, wtitle.c_str(), WS_POPUP, 0, 0, sw, sh,
        nullptr, nullptr, wc.hInstance, nullptr);
    g_overlayHwnd = hwnd;
    SetLayeredWindowAttributes(hwnd, 0, 255, LWA_ALPHA);
    ShowWindow(hwnd, SW_SHOWDEFAULT);
    UpdateWindow(hwnd);
    g_topmost = true;

    ID3D11Device* dev = nullptr; ID3D11DeviceContext* ctx = nullptr;
    IDXGISwapChain* sc = nullptr;
    DXGI_SWAP_CHAIN_DESC sd{};
    sd.BufferCount = 2;
    sd.BufferDesc.Width = sw; sd.BufferDesc.Height = sh;
    sd.BufferDesc.Format = DXGI_FORMAT_R8G8B8A8_UNORM;
    sd.BufferUsage = DXGI_USAGE_RENDER_TARGET_OUTPUT;
    sd.OutputWindow = hwnd;
    sd.SampleDesc.Count = 1;
    sd.Windowed = TRUE;
    sd.SwapEffect = DXGI_SWAP_EFFECT_DISCARD;
    D3D11CreateDeviceAndSwapChain(nullptr, D3D_DRIVER_TYPE_HARDWARE, nullptr, 0,
        nullptr, 0, D3D11_SDK_VERSION, &sd, &sc, &dev, nullptr, &ctx);

    ID3D11RenderTargetView* rtv = nullptr;
    {
        ID3D11Texture2D* bb;
        sc->GetBuffer(0, __uuidof(ID3D11Texture2D), (void**)&bb);
        dev->CreateRenderTargetView(bb, nullptr, &rtv);
        bb->Release();
    }

    IMGUI_CHECKVERSION();
    ImGui::CreateContext();
    ImGuiIO& io = ImGui::GetIO();
    io.ConfigFlags |= ImGuiConfigFlags_NavEnableKeyboard;
    ApplyWraithTheme();
    ImGui_ImplWin32_Init(hwnd);
    ImGui_ImplDX11_Init(dev, ctx);

    if (P.attach()) g_gameHwnd = FindWindowW(nullptr, L"RobRun");
    logf("[INIT] Robrun Wraith  --  INSERT toggles menu");

    static bool prevMenuDown = false;
    MSG msg{};
    while (msg.message != WM_QUIT) {
        if (PeekMessage(&msg, nullptr, 0, 0, PM_REMOVE)) {
            TranslateMessage(&msg); DispatchMessage(&msg); continue;
        }
        ImGui_ImplDX11_NewFrame();
        ImGui_ImplWin32_NewFrame();
        ImGui::NewFrame();

        // menu toggle key (edge-triggered)
        bool menuDown = (GetAsyncKeyState(cfg_menu_key) & 0x8000) != 0;
        if (menuDown && !prevMenuDown) cfg_open = !cfg_open;
        prevMenuDown = menuDown;

        updateKeyCapture();

        if (P.attach()) { updateBounds(); updateTopmost(); }

        ImDrawList* dl = ImGui::GetBackgroundDrawList();
        if (P.alive()) {
            drawPlayerEsp(dl, g_sw, g_sh);
            drawWorldEsp(dl, g_sw, g_sh);
            drawFov(dl, g_sw, g_sh);
            doTriggerbot();
            doSmoothAimbot();
        }

        if (cfg_open) drawMenu();

        ImGui::Render();
        const float clear[4] = { 0, 0, 0, 0 };
        ctx->OMSetRenderTargets(1, &rtv, nullptr);
        ctx->ClearRenderTargetView(rtv, clear);
        ImGui_ImplDX11_RenderDrawData(ImGui::GetDrawData());
        sc->Present(1, 0);
    }

    ImGui_ImplDX11_Shutdown();
    ImGui_ImplWin32_Shutdown();
    ImGui::DestroyContext();
    P.detach();
    return 0;
}
