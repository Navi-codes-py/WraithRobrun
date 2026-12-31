// Robrun Wraith — external overlay (C++20, ImGui + DX11)
// EAC: RPM reads + own overlay window only. No writes, no injection.
// Hardened: limited handle opened/closed per read burst, NtReadVirtualMemory,
//           jittered + cached pointer chain, topmost only while game is
//           foreground, overlay bounded to game client rect, in-memory config.

#define ROBRUN_EXE "Robrun.exe"

#include <windows.h>
#include <d3d11.h>
#include <dxgi.h>
#include <dwmapi.h>
#include <tlhelp32.h>
#include <cstdio>
#include <cstdint>
#include <cmath>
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

// ============================ NATIVE READ ===================================
typedef NTSTATUS(NTAPI* pNtReadVirtualMemory)(HANDLE, PVOID, PVOID, SIZE_T, PSIZE_T);
static pNtReadVirtualMemory g_ntRead = nullptr;

static void initNativeRead() {
    HMODULE nt = GetModuleHandleW(L"ntdll.dll");
    if (nt) g_ntRead = (pNtReadVirtualMemory)GetProcAddress(nt, "NtReadVirtualMemory");
}

// ============================ PROCESS =======================================
// Deliberately does NOT hold a handle. Each read burst opens a
// PROCESS_QUERY_LIMITED_INFORMATION handle, reads, and closes it.
// This is the main stealth win vs. a permanent PROCESS_VM_READ handle.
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
            if (_stricmp(pe.szExeFile, ROBRUN_EXE) == 0) { pid = pe.th32ProcessID; break; }
        CloseHandle(snap);
        if (!pid) return false;

        // one-time module snapshot to get the base address
        HANDLE ms = CreateToolhelp32Snapshot(TH32CS_SNAPMODULE | TH32CS_SNAPMODULE32, pid);
        if (ms == INVALID_HANDLE_VALUE) return false;
        MODULEENTRY32 me{ sizeof(me) };
        for (BOOL ok = Module32First(ms, &me); ok; ok = Module32Next(ms, &me))
            if (_stricmp(me.szModule, ROBRUN_EXE) == 0) { base = (uintptr_t)me.modBaseAddr; break; }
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

    // opens a limited handle per burst; caller reads several fields then closes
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

// ============================ STATE =========================================
static Proc P;
static uintptr_t g_camMatrix = 0;
static std::vector<std::string> g_log;
static HWND g_gameHwnd = nullptr;
static HWND g_overlayHwnd = nullptr;
static bool g_topmost = false;

static bool  cfg_open      = true;
static bool  cfg_esp       = true;
static bool  cfg_aim       = false;
static bool  cfg_fovdraw   = true;
static bool  cfg_teamcheck = true;
static bool  cfg_vischeck  = true;
static float cfg_fov       = 220.0f;
static float cfg_smooth    = 5.0f;
static int   config_bone   = 0;
static int   cfg_aimkey    = VK_XBUTTON2;
static bool  cfg_waitkey   = false;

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

// ============================ OFFSET RESOLVER ===============================
struct Report {
    int found = 0, guessed = 0, failed = 0;
    bool ok(const char* n, uintptr_t v) {
        char b[256]; snprintf(b,sizeof(b),"[OK]   %-24s 0x%llX",n,(unsigned long long)v);
        g_log.push_back(b); ++found; return true;
    }
    bool guess(const char* n, uintptr_t v) {
        char b[256]; snprintf(b,sizeof(b),"[WARN] %-24s 0x%llX (sig)",n,(unsigned long long)v);
        g_log.push_back(b); ++guessed; return true;
    }
    bool fail(const char* n, const char* w) {
        char b[256]; snprintf(b,sizeof(b),"[FAIL] %-24s %s",n,w);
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

// ============================ ESP / FOV =====================================
struct Chain {
    uintptr_t bm = 0, bmBem = 0, bemPlayer = 0, playerChar = 0, charTf = 0;
};
static Chain g_chain;
static int   g_chainCountdown = 0;

static void refreshChain() {
    if (g_chainCountdown-- > 0 && g_chain.charTf) return;
    g_chainCountdown = 10 + (int)(g_rng() % 11); // jittered 10..20 frames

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

static bool worldToScreen(const float m[16], float wx,float wy,float wz,
                          float sw,float sh, float& rx,float& ry) {
    float x=wx*m[0]+wy*m[1]+wz*m[2]+m[3];
    float y=wx*m[4]+wy*m[5]+wz*m[6]+m[7];
    float w=wx*m[12]+wy*m[13]+wz*m[14]+m[15];
    if (w<=0.001f) return false;
    rx = (sw*0.5f) + (sw*0.5f)*(x/w);
    ry = (sh*0.5f) - (sh*0.5f)*(y/w);
    return true;
}

static void drawEsp(ImDrawList* dl, float sw, float sh) {
    if (!cfg_esp || !g_camMatrix || !P.pid) return;

    // occasionally skip a frame's ESP read so the access pattern isn't uniform
    if ((g_rng() % 16) == 0) return;

    refreshChain();
    if (!g_chain.charTf) return;

    HANDLE h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, P.pid);
    if (!h) return;

    float m[16], pos[3]{};
    bool okm = P.rdOpen(h, g_camMatrix, m);
    bool okp = okm && P.rdOpen(h, g_chain.charTf + 0x10, pos);
    CloseHandle(h);
    if (!okp) return;

    float sx2, sy2;
    if (worldToScreen(m, pos[0],pos[1],pos[2], sw,sh, sx2,sy2)) {
        dl->AddRect(ImVec2(sx2-30, sy2-60), ImVec2(sx2+30, sy2+60),
                    IM_COL32(170, 90, 255, 230), 0.f, 0, 1.6f);
        dl->AddText(ImVec2(sx2-30, sy2-78), IM_COL32(255,255,255,255), "PLAYER");
    }
}

static void drawFov(ImDrawList* dl, float sw, float sh) {
    if (!cfg_fovdraw) return;
    dl->AddCircle(ImVec2(sw*0.5f, sh*0.5f), cfg_fov,
                  IM_COL32(170, 90, 255, 150), 64, 1.6f);
}

// ============================ TOPMOST / BOUNDS ==============================
static void updateTopmost() {
    if (!g_overlayHwnd) return;
    if (!g_gameHwnd)
        g_gameHwnd = FindWindowW(nullptr, L"RobRun");
    bool shouldBe = g_gameHwnd && GetForegroundWindow() == g_gameHwnd;
    if (shouldBe == g_topmost) return;
    SetWindowPos(g_overlayHwnd,
        shouldBe ? HWND_TOPMOST : HWND_NOTOPMOST,
        0,0,0,0, SWP_NOMOVE|SWP_NOSIZE|SWP_NOACTIVATE);
    g_topmost = shouldBe;
}

// bound the overlay to the game's client rect instead of the whole screen
static void updateBounds() {
    if (!g_overlayHwnd || !g_gameHwnd) return;
    RECT rc{};
    if (!GetClientRect(g_gameHwnd, &rc)) return;
    POINT tl{ rc.left, rc.top }, br{ rc.right, rc.bottom };
    ClientToScreen(g_gameHwnd, &tl);
    ClientToScreen(g_gameHwnd, &br);
    int w = br.x - tl.x, h = br.y - tl.y;
    if (w <= 0 || h <= 0) return;
    RECT cur{};
    GetWindowRect(g_overlayHwnd, &cur);
    if (cur.left == tl.x && cur.top == tl.y &&
        cur.right - cur.left == w && cur.bottom - cur.top == h) return;
    SetWindowPos(g_overlayHwnd, nullptr, tl.x, tl.y, w, h,
                 SWP_NOZORDER|SWP_NOACTIVATE);
}

// ============================ THEME =========================================
static void ApplyWraithTheme() {
    ImGuiStyle& s = ImGui::GetStyle();
    ImVec4* c = s.Colors;
    s.WindowRounding = 8.f; s.ChildRounding = 6.f; s.FrameRounding = 5.f;
    s.PopupRounding = 6.f; s.ScrollbarRounding = 6.f; s.GrabRounding = 4.f;
    s.TabRounding = 5.f;
    s.WindowPadding = ImVec2(14, 12); s.FramePadding = ImVec2(10, 6);
    s.ItemSpacing = ImVec2(10, 8); s.ItemInnerSpacing = ImVec2(8, 6);
    s.ScrollbarSize = 12.f; s.WindowBorderSize = 1.f; s.FrameBorderSize = 0.f;

    const ImVec4 purple      = ImVec4(0.62f, 0.32f, 0.98f, 1.00f);
    const ImVec4 purpleHover = ImVec4(0.70f, 0.42f, 1.00f, 1.00f);
    const ImVec4 purpleDim   = ImVec4(0.32f, 0.16f, 0.55f, 1.00f);
    const ImVec4 white       = ImVec4(0.94f, 0.92f, 1.00f, 1.00f);
    const ImVec4 grey        = ImVec4(0.55f, 0.53f, 0.66f, 1.00f);

    c[ImGuiCol_Text] = white;
    c[ImGuiCol_TextDisabled] = grey;
    c[ImGuiCol_WindowBg] = ImVec4(0.055f, 0.045f, 0.085f, 0.97f);
    c[ImGuiCol_ChildBg]  = ImVec4(0.035f, 0.028f, 0.055f, 0.95f);
    c[ImGuiCol_PopupBg]  = ImVec4(0.045f, 0.036f, 0.075f, 0.98f);
    c[ImGuiCol_Border]   = ImVec4(0.30f, 0.16f, 0.52f, 0.60f);
    c[ImGuiCol_BorderShadow] = ImVec4(0,0,0,0);
    c[ImGuiCol_FrameBg] = ImVec4(0.10f, 0.08f, 0.16f, 1.00f);
    c[ImGuiCol_FrameBgHovered] = ImVec4(0.16f, 0.12f, 0.26f, 1.00f);
    c[ImGuiCol_FrameBgActive] = purpleDim;
    c[ImGuiCol_TitleBg] = ImVec4(0.035f, 0.028f, 0.055f, 1.00f);
    c[ImGuiCol_TitleBgActive] = ImVec4(0.09f, 0.06f, 0.16f, 1.00f);
    c[ImGuiCol_TitleBgCollapsed] = ImVec4(0.035f, 0.028f, 0.055f, 0.85f);
    c[ImGuiCol_Tab] = ImVec4(0.09f, 0.07f, 0.15f, 1.00f);
    c[ImGuiCol_TabHovered] = purpleDim;
    c[ImGuiCol_TabActive] = ImVec4(0.22f, 0.13f, 0.38f, 1.00f);
    c[ImGuiCol_TabUnfocused] = ImVec4(0.06f, 0.05f, 0.10f, 1.00f);
    c[ImGuiCol_TabUnfocusedActive] = ImVec4(0.14f, 0.09f, 0.25f, 1.00f);
    c[ImGuiCol_Button] = ImVec4(0.20f, 0.12f, 0.34f, 1.00f);
    c[ImGuiCol_ButtonHovered] = purple;
    c[ImGuiCol_ButtonActive] = purpleHover;
    c[ImGuiCol_CheckMark] = purpleHover;
    c[ImGuiCol_SliderGrab] = purple;
    c[ImGuiCol_SliderGrabActive] = purpleHover;
    c[ImGuiCol_Separator] = ImVec4(0.28f, 0.16f, 0.48f, 0.50f);
    c[ImGuiCol_SeparatorHovered] = purple;
    c[ImGuiCol_SeparatorActive] = purpleHover;
    c[ImGuiCol_ScrollbarBg] = ImVec4(0.03f, 0.024f, 0.05f, 0.80f);
    c[ImGuiCol_ScrollbarGrab] = ImVec4(0.28f, 0.16f, 0.48f, 1.00f);
    c[ImGuiCol_ScrollbarGrabHovered] = purple;
    c[ImGuiCol_ScrollbarGrabActive] = purpleHover;
    c[ImGuiCol_Header] = ImVec4(0.18f, 0.11f, 0.30f, 1.00f);
    c[ImGuiCol_HeaderHovered] = purpleDim;
    c[ImGuiCol_HeaderActive] = purple;
    c[ImGuiCol_ResizeGrip] = ImVec4(0.30f, 0.16f, 0.52f, 0.60f);
    c[ImGuiCol_ResizeGripHovered] = purple;
    c[ImGuiCol_ResizeGripActive] = purpleHover;
}

// ============================ WINDOW PROC ===================================
static LRESULT CALLBACK WndProc(HWND hWnd, UINT msg, WPARAM wp, LPARAM lp) {
    if (ImGui_ImplWin32_WndProcHandler(hWnd, msg, wp, lp)) return true;
    switch (msg) {
        case WM_DESTROY: PostQuitMessage(0); return 0;
        case WM_KEYDOWN: if (wp == VK_INSERT) cfg_open = !cfg_open; break;
    }
    return DefWindowProc(hWnd, msg, wp, lp);
}

// ============================ MAIN ==========================================
int main() {
    initNativeRead();

    const std::string title = randTitle();

    WNDCLASSEX wc{ sizeof(wc) };
    wc.style = CS_CLASSDC;
    wc.lpfnWndProc = WndProc;
    wc.hInstance = GetModuleHandle(nullptr);
    wc.lpszClassName = title.c_str();
    wc.hCursor = LoadCursor(nullptr, IDC_ARROW);
    RegisterClassEx(&wc);

    int sw = GetSystemMetrics(SM_CXSCREEN), sh = GetSystemMetrics(SM_CYSCREEN);
    HWND hwnd = CreateWindowExW(
        WS_EX_TOPMOST | WS_EX_TRANSPARENT | WS_EX_LAYERED |
        WS_EX_NOACTIVATE | WS_EX_TOOLWINDOW,
        wc.lpszClassName, title.c_str(), WS_POPUP, 0, 0, sw, sh,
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

    if (P.attach()) { g_gameHwnd = FindWindowW(nullptr, L"RobRun"); }
    logf("[INIT] Robrun Wraith — INSERT toggles menu");

    MSG msg{};
    while (msg.message != WM_QUIT) {
        if (PeekMessage(&msg, nullptr, 0, 0, PM_REMOVE)) {
            TranslateMessage(&msg); DispatchMessage(&msg); continue;
        }
        ImGui_ImplDX11_NewFrame();
        ImGui_ImplWin32_NewFrame();
        ImGui::NewFrame();

        if (P.attach()) {
            updateBounds();
            updateTopmost();
        }

        ImDrawList* dl = ImGui::GetBackgroundDrawList();
        if (P.alive()) {
            drawEsp(dl, (float)sw, (float)sh);
            drawFov(dl, (float)sw, (float)sh);
        }

        if (cfg_open) {
            ImGui::SetNextWindowPos(ImVec2(30, 30), ImGuiCond_FirstUseEver);
            ImGui::SetNextWindowSize(ImVec2(380, 540), ImGuiCond_FirstUseEver);
            ImGui::Begin("Robrun Wraith", &cfg_open, ImGuiWindowFlags_NoCollapse);

            if (ImGui::BeginTabBar("tabs")) {
                if (ImGui::BeginTabItem("Aim")) {
                    ImGui::Checkbox("Enable Aim Assist", &cfg_aim);
                    ImGui::Checkbox("Draw FOV", &cfg_fovdraw);
                    ImGui::SliderFloat("FOV", &cfg_fov, 40.f, 600.f);
                    ImGui::SliderFloat("Smooth", &cfg_smooth, 0.1f, 30.f);
                    ImGui::Checkbox("Team Check", &cfg_teamcheck);
                    ImGui::Checkbox("Visibility Check", &cfg_vischeck);
                    ImGui::RadioButton("Head", &config_bone, 0); ImGui::SameLine();
                    ImGui::RadioButton("Chest", &config_bone, 1);
                    if (ImGui::Button("Set Aim Key")) cfg_waitkey = true;
                    if (cfg_waitkey) {
                        for (int k=1;k<256;++k)
                            if (GetAsyncKeyState(k)&0x8000) { cfg_aimkey=k; cfg_waitkey=false; break; }
                        ImGui::Text("press a key...");
                    } else ImGui::Text("Aim Key: 0x%X", cfg_aimkey);
                    ImGui::EndTabItem();
                }
                if (ImGui::BeginTabItem("Visuals")) {
                    ImGui::Checkbox("ESP", &cfg_esp);
                    ImGui::EndTabItem();
                }
                if (ImGui::BeginTabItem("Offsets")) {
                    ImGui::Text("Camera matrix: %s", g_camMatrix ? "resolved" : "missing");
                    if (ImGui::Button("Find Offsets", ImVec2(-1, 32))) findOffsets();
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