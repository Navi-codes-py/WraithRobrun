// Robrun Wraith — external overlay (C++20, ImGui + DX11)
// EAC: RPM reads + own overlay window only. No writes, no injection.

#include <windows.h>
#include <winternl.h>
#include <psapi.h>
#include <d3d11.h>
#include <dxgi.h>
#include <dwmapi.h>
#include <tlhelp32.h>
#include <cstdio>
#include <cstdarg>
#include <cstdint>
#include <cmath>
#include <cstring>
#include <cwchar>
#include <vector>
#include <string>
#include <algorithm>
#include <random>
#include <unordered_map>

#include "imgui.h"
#include "imgui_impl_dx11.h"
#include "imgui_impl_win32.h"
#pragma comment(lib, "d3d11.lib")
#pragma comment(lib, "dxgi.lib")
#pragma comment(lib, "dwmapi.lib")
#pragma comment(lib, "psapi.lib")

static void logLine(const char* s);

extern IMGUI_IMPL_API LRESULT ImGui_ImplWin32_WndProcHandler(HWND, UINT, WPARAM, LPARAM);

// ============================ OFFSETS =======================================
static const uint32_t GOM_RVA             = 0x2277BB8;
static const uint32_t OFF_UNITYENTRY_GAME = 0x28;
static const uint32_t OFF_GAME_GAMEMODEL  = 0xD0;
static const uint32_t OFF_GAMEMODEL_BM    = 0x50;
static const uint32_t OFF_BM_CAMERA       = 0x360;
static const uint32_t OFF_GAME_UPDATERS   = 0x20;
static const uint32_t OFF_BU_CAMUPDATER   = 0x88;
static const uint32_t OFF_BM_BEM          = 0x4A0;
static const uint32_t OFF_BEM_PLAYER      = 0x88;
static const uint32_t OFF_PLAYER_CHAR     = 0x20;
static const uint32_t OFF_CHAR_TRANSFORM  = 0x58;

static const uint32_t OFF_BEM_PLAYERS_PTR = 0x90;
static const uint32_t OFF_BEM_PLAYERS_CNT = 0x98;
static const int      MAX_PLAYERS         = 64;

static const uint32_t OFF_CHAR_HP         = 0x100;
static const uint32_t OFF_CHAR_MAXHP      = 0x104;
static const uint32_t OFF_CHAR_TEAM       = 0x108;

static const uint32_t OFF_BM_CARS         = 0x4B8;
static const uint32_t OFF_BM_VANS         = 0x4C0;
static const uint32_t OFF_BM_HELIS        = 0x4C8;
static const uint32_t OFF_VEHICLE_TF      = 0x30;
static const int      MAX_WORLD_ENTITIES  = 64;

// ============================ NATIVE READ ===================================
typedef NTSTATUS(NTAPI* pNtReadVirtualMemory)(HANDLE, PVOID, PVOID, SIZE_T, PSIZE_T);
static pNtReadVirtualMemory g_ntRead = nullptr;

static void initNativeRead() {
    HMODULE nt = GetModuleHandleW(L"ntdll.dll");
    if (nt) g_ntRead = (pNtReadVirtualMemory)GetProcAddress(nt, "NtReadVirtualMemory");
}

// ============================ PROCESS =======================================
static HANDLE g_hProc = nullptr;

static bool  g_attachThrottled = false;
static DWORD g_attachNextTry   = 0;

static uintptr_t mainModuleBase(DWORD pid) {
    uintptr_t b = 0;
    HANDLE s = CreateToolhelp32Snapshot(TH32CS_SNAPMODULE | TH32CS_SNAPMODULE32, pid);
    if (s == INVALID_HANDLE_VALUE) return 0;
    MODULEENTRY32W me{ sizeof(me) };
    if (Module32FirstW(s, &me)) b = (uintptr_t)me.modBaseAddr;
    CloseHandle(s);
    return b;
}

// Is this process a Unity Mono game?  Mono ships mono.dll (or mono-2.0-*.dll).
static bool hasMono(DWORD pid, uintptr_t* outBase = nullptr) {
    HANDLE h = OpenProcess(PROCESS_QUERY_INFORMATION | PROCESS_VM_READ, FALSE, pid);
    if (!h) h = OpenProcess(PROCESS_VM_READ | PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pid);
    if (!h) return false;
    bool found = false;
    HMODULE mods[1024]; DWORD need = 0;
    BOOL ok = EnumProcessModulesEx(h, mods, sizeof(mods), &need, LIST_MODULES_ALL);
    DWORD err = ok ? 0 : GetLastError();
    int n = ok ? (int)(need / sizeof(HMODULE)) : 0;
    if (n > (int)(sizeof(mods)/sizeof(HMODULE))) n = (int)(sizeof(mods)/sizeof(HMODULE));
    for (int i = 0; i < n; ++i) {
        wchar_t nm[MAX_PATH]{};
        if (GetModuleBaseNameW(h, mods[i], nm, MAX_PATH) &&
            _wcsnicmp(nm, L"mono", 4) == 0 &&
            wcsstr(nm, L".dll")) {
            if (outBase) *outBase = (uintptr_t)mods[i];
            found = true; break;
        }
    }
    if (!found && n == 0) {
        char d[128];
        snprintf(d, sizeof(d), "[DBG] hasMono pid=%lu enum ok=%d err=%lu mods=0",
                 pid, (int)ok, (unsigned long)err);
        logLine(d);
    }
    CloseHandle(h);
    return found;
}

// EAC makes EnumProcessModulesEx blind, so confirm the runtime by scanning
// committed memory for a marker string instead.
static bool scanMarker(DWORD pid, const char* marker,
                       uintptr_t* outAddr = nullptr, uintptr_t* outBase = nullptr) {
    HANDLE h = OpenProcess(PROCESS_QUERY_INFORMATION | PROCESS_VM_READ, FALSE, pid);
    if (!h) h = OpenProcess(PROCESS_VM_READ | PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pid);
    if (!h) return false;

    const size_t mlen = strlen(marker);
    uintptr_t addr = 0;
    MEMORY_BASIC_INFORMATION mbi{};
    bool hit = false;
    std::vector<BYTE> buf;

    while (VirtualQueryEx(h, (LPCVOID)addr, &mbi, sizeof(mbi))) {
        uintptr_t next = (uintptr_t)mbi.BaseAddress + mbi.RegionSize;
        if (next <= addr) break;
        if (mbi.State == MEM_COMMIT &&
            (mbi.Protect & (PAGE_READONLY | PAGE_READWRITE | PAGE_WRITECOPY |
                            PAGE_EXECUTE_READ | PAGE_EXECUTE_READWRITE |
                            PAGE_EXECUTE_WRITECOPY)) &&
            !(mbi.Protect & PAGE_GUARD) &&
            mbi.RegionSize >= 0x1000) {

            const size_t CHUNK = 0x10000;
            for (uintptr_t off = 0; off < mbi.RegionSize; off += CHUNK) {
                size_t want = (size_t)std::min<size_t>(CHUNK, (size_t)(mbi.RegionSize - off));
                buf.resize(want);
                SIZE_T got = 0;
                uintptr_t p = (uintptr_t)mbi.BaseAddress + off;
                bool ok = g_ntRead ? (g_ntRead(h, (PVOID)p, buf.data(), want, &got) == 0)
                                   : (ReadProcessMemory(h, (LPCVOID)p, buf.data(), want, &got) != 0);
                if (!ok || got < mlen) continue;
                for (size_t i = 0; i + mlen <= got; ++i) {
                    if (memcmp(&buf[i], marker, mlen) == 0) {
                        if (outAddr) *outAddr = p + i;
                        if (outBase) *outBase = (uintptr_t)mbi.AllocationBase;
                        hit = true;
                        break;
                    }
                }
                if (hit) break;
            }
        }
        if (hit) break;
        addr = next;
        if (addr >= 0x00007FFFFFFFFFFFULL) break;
    }
    CloseHandle(h);
    return hit;
}

// Cheap name fast-path: the game exe and its launcher-ish siblings.
static bool looksLikeGame(const wchar_t* name) {
    if (!name || !*name) return false;
    if (wcsstr(name, L"CrashHandler")) return false;
    if (wcsstr(name, L"Shipping")) return true;
    if (wcsstr(name, L"robrun") || wcsstr(name, L"rob run") || wcsstr(name, L"rob-run")) return true;
    if (wcsstr(name, L"ROB") && wcsstr(name, L"RUN")) return true;
    return false;
}

struct Proc {
    uintptr_t base   = 0;
    uintptr_t g_base = 0;
    DWORD     pid    = 0;

    template<typename T> bool rdOpen(HANDLE h, uintptr_t a, T& o) const {
        if (!a || !h) return false;
        SIZE_T g = 0;
        if (g_ntRead) {
            NTSTATUS st = g_ntRead(h, (PVOID)a, &o, sizeof(T), &g);
            return st == 0 && g == sizeof(T);
        }
        return ReadProcessMemory(h, (LPCVOID)a, &o, sizeof(T), &g) && g == sizeof(T);
    }

    bool attach() {
        if (g_base && g_hProc) return true;
        pid = 0; base = 0; g_base = 0;
        if (g_hProc) { CloseHandle(g_hProc); g_hProc = nullptr; }

        // ---- 1) Name fast-path, confirmed by a loaded mono*.dll or a memory marker ----
        HANDLE snap = CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0);
        if (snap == INVALID_HANDLE_VALUE) return false;
        PROCESSENTRY32W pe{ sizeof(pe) };
        DWORD bestPid = 0;

        for (BOOL ok = Process32FirstW(snap, &pe); ok; ok = Process32NextW(snap, &pe)) {
            if (!looksLikeGame(pe.szExeFile)) continue;
            uintptr_t gb = 0;
            bool isMono = hasMono(pe.th32ProcessID, &gb);
            char d[192];
            snprintf(d, sizeof(d), "[DBG] name-match %ls pid=%lu Mono=%s",
                     pe.szExeFile, pe.th32ProcessID, isMono ? "yes" : "no");
            logLine(d);
            if (isMono) { bestPid = pe.th32ProcessID; break; }

            // Module enum is blind on EAC — confirm the runtime by scanning memory.
            uintptr_t a = 0;
            if (scanMarker(pe.th32ProcessID, "GameAssembly.dll", &a)) {
                snprintf(d, sizeof(d), "[DBG] scan: GameAssembly.dll in pid=%lu", pe.th32ProcessID);
                logLine(d); bestPid = pe.th32ProcessID; break;
            }
            if (scanMarker(pe.th32ProcessID, "il2cpp_init", &a)) {
                snprintf(d, sizeof(d), "[DBG] scan: il2cpp_init in pid=%lu", pe.th32ProcessID);
                logLine(d); bestPid = pe.th32ProcessID; break;
            }
            if (scanMarker(pe.th32ProcessID, "mono_image_open_from_data", &a)) {
                snprintf(d, sizeof(d), "[DBG] scan: mono_image_open_from_data in pid=%lu", pe.th32ProcessID);
                logLine(d); bestPid = pe.th32ProcessID; break;
            }
        }

        // ---- 2) No confirmed name match: sweep everything for mono*.dll ----
        if (!bestPid) {
            for (BOOL ok = Process32FirstW(snap, &pe); ok; ok = Process32NextW(snap, &pe)) {
                if (pe.th32ProcessID == 0) continue;
                uintptr_t gb = 0;
                if (hasMono(pe.th32ProcessID, &gb)) {
                    char d[192];
                    snprintf(d, sizeof(d), "[DBG] Mono in: %ls pid=%lu base=0x%llX",
                             pe.szExeFile, pe.th32ProcessID, (unsigned long long)gb);
                    logLine(d);
                    bestPid = pe.th32ProcessID;
                    break;
                }
            }
        }

        // ---- 3) Still nothing: dump exes ----
        if (!bestPid) {
            logLine("[DBG] no Unity/Mono process found - all exes:");
            for (BOOL ok = Process32FirstW(snap, &pe); ok; ok = Process32NextW(snap, &pe)) {
                size_t len = wcslen(pe.szExeFile);
                if (len > 4 && _wcsicmp(pe.szExeFile + len - 4, L".exe") == 0) {
                    char d[128];
                    snprintf(d, sizeof(d), "[DBG]   %ls pid=%lu",
                             pe.szExeFile, pe.th32ProcessID);
                    logLine(d);
                }
            }
        }
        CloseHandle(snap);

        pid = bestPid;
        if (!pid) {
            logLine("[FAIL] no Unity/Mono process (enum blind + scan found no marker)");
            return false;
        }

        // ---- open with the strongest rights first ----
        g_hProc = OpenProcess(PROCESS_QUERY_INFORMATION | PROCESS_VM_READ, FALSE, pid);
        DWORD openErr = g_hProc ? 0 : GetLastError();
        if (!g_hProc)
            g_hProc = OpenProcess(PROCESS_VM_READ | PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pid);
        if (!g_hProc)
            g_hProc = OpenProcess(PROCESS_VM_READ, FALSE, pid);
        if (!g_hProc) {
            char b[200];
            snprintf(b, sizeof(b),
                     "[FAIL] OpenProcess pid=%lu err=%lu -> run overlay as Administrator",
                     pid, openErr);
            logLine(b);
            pid = 0;
            return false;
        }

        // ============ Resolve base ============
        // IL2CPP: GameAssembly.dll.  Mono: the main game exe itself.
        g_base = 0;
        uintptr_t imageBase = mainModuleBase(pid);
        {
            HMODULE mods[1024]; DWORD need = 0;
            BOOL okEnum = EnumProcessModulesEx(g_hProc, mods, sizeof(mods), &need, LIST_MODULES_ALL);
            DWORD eErr = okEnum ? 0 : GetLastError();
            if (okEnum) {
                int n = (int)(need / sizeof(HMODULE));
                if (n > (int)(sizeof(mods) / sizeof(HMODULE)))
                    n = (int)(sizeof(mods) / sizeof(HMODULE));
                for (int i = 0; i < n; ++i) {
                    uintptr_t mb = (uintptr_t)mods[i];
                    if (!mb) continue;
                    if (!imageBase) imageBase = mb;
                    wchar_t nm[MAX_PATH]{};
                    if (GetModuleBaseNameW(g_hProc, mods[i], nm, MAX_PATH) &&
                        _wcsicmp(nm, L"GameAssembly.dll") == 0) {
                        g_base = mb;
                        break;
                    }
                }
            }
            char d[220];
            snprintf(d, sizeof(d), "[DBG] enum ok=%d err=%lu imageBase=0x%llX base=0x%llX",
                     (int)okEnum, (unsigned long)eErr,
                     (unsigned long long)imageBase, (unsigned long long)g_base);
            logLine(d);
        }

        // IL2CPP path: scan for the il2cpp PE if the module list missed it.
        if (!g_base) {
            uintptr_t addr = imageBase;
            MEMORY_BASIC_INFORMATION mbi{};
            while (VirtualQueryEx(g_hProc, (LPCVOID)addr, &mbi, sizeof(mbi))) {
                if (mbi.State == MEM_COMMIT &&
                    (mbi.Type == MEM_IMAGE || mbi.Type == MEM_MAPPED || mbi.Type == MEM_PRIVATE) &&
                    (mbi.Protect & (PAGE_READONLY | PAGE_READWRITE | PAGE_WRITECOPY |
                                    PAGE_EXECUTE_READ | PAGE_EXECUTE_READWRITE |
                                    PAGE_EXECUTE_WRITECOPY)) &&
                    mbi.RegionSize >= 0x1000) {
                    WORD mz = 0;
                    if (rdOpen(g_hProc, (uintptr_t)mbi.BaseAddress, mz) && mz == 0x5A4D) {
                        uint32_t peOff = 0;
                        if (rdOpen(g_hProc, (uintptr_t)mbi.BaseAddress + 0x3C, peOff) &&
                            peOff < 0x2000) {
                            uintptr_t nt = (uintptr_t)mbi.BaseAddress + peOff;
                            uint32_t sig = 0; rdOpen(g_hProc, nt, sig);
                            if (sig == 0x00004550) {
                                uint32_t expRva = 0, expSize = 0;
                                rdOpen(g_hProc, nt + 0x18 + 0x70, expRva);
                                rdOpen(g_hProc, nt + 0x18 + 0x74, expSize);
                                bool hasIl2 = false;
                                if (expRva && expSize) {
                                    uintptr_t exp = (uintptr_t)mbi.BaseAddress + expRva;
                                    uint32_t numNames = 0, namesRva = 0;
                                    rdOpen(g_hProc, exp + 0x18, numNames);
                                    rdOpen(g_hProc, exp + 0x20, namesRva);
                                    for (uint32_t i = 0; i < numNames && i < 128; ++i) {
                                        uint32_t nameRva = 0;
                                        rdOpen(g_hProc, (uintptr_t)mbi.BaseAddress + namesRva + i * 4, nameRva);
                                        if (!nameRva) continue;
                                        char nbuf[64]{};
                                        SIZE_T g = 0;
                                        bool okR = g_ntRead
                                            ? (g_ntRead(g_hProc, (PVOID)((uintptr_t)mbi.BaseAddress + nameRva),
                                                        nbuf, sizeof(nbuf) - 1, &g) == 0)
                                            : (ReadProcessMemory(g_hProc,
                                                        (LPCVOID)((uintptr_t)mbi.BaseAddress + nameRva),
                                                        nbuf, sizeof(nbuf) - 1, &g) != 0);
                                        if (!okR) continue;
                                        if (strncmp(nbuf, "il2cpp", 6) == 0) { hasIl2 = true; break; }
                                    }
                                }
                                if (hasIl2) {
                                    g_base = (uintptr_t)mbi.BaseAddress;
                                    char d[160];
                                    snprintf(d, sizeof(d), "[OK] scan found il2cpp image 0x%llX",
                                             (unsigned long long)g_base);
                                    logLine(d);
                                    break;
                                }
                            }
                        }
                    }
                }
                uintptr_t next = (uintptr_t)mbi.BaseAddress + mbi.RegionSize;
                if (next <= addr) break;
                addr = next;
                if (addr >= 0x00007FFFFFFFFFFFULL) break;
            }
        }

        // Mono build (no GameAssembly.dll): the game exe base is what the chain reads from.
        if (!g_base && imageBase) {
            g_base = imageBase;
            logLine("[OK] no GameAssembly.dll -> using main exe base (Mono/Unity)");
        }

        if (!g_base) {
            logLine("[FAIL] base=0: neither GameAssembly.dll nor a main exe base resolved");
            CloseHandle(g_hProc); g_hProc = nullptr;
            pid = 0;
            return false;
        }
        {
            char b[160];
            snprintf(b, sizeof(b), "[OK] attached pid=%lu base=0x%llX",
                     pid, (unsigned long long)g_base);
            logLine(b);
        }
        return true;
    }

    void detach() {
        if (g_hProc) { CloseHandle(g_hProc); g_hProc = nullptr; }
        g_base = 0; base = 0; pid = 0;
    }
};

static Proc P;

static inline uintptr_t procBase() { return P.g_base; }

static bool procAlive() {
    if (!P.pid || !g_hProc) return false;
    DWORD code = 0;
    return GetExitCodeProcess(g_hProc, &code) && code == STILL_ACTIVE;
}

static bool ensureProc() {
    if (P.g_base && g_hProc) {
        if (!procAlive()) { P.detach(); return false; }
        return true;
    }
    DWORD now = GetTickCount();
    if (g_attachThrottled && now < g_attachNextTry) return false;
    if (!P.attach()) {
        g_attachThrottled = true;
        g_attachNextTry   = now + 2000;
        return false;
    }
    if (!procAlive()) {
        P.detach();
        g_attachThrottled = true;
        g_attachNextTry   = now + 2000;
        return false;
    }
    g_attachThrottled = false;
    return true;
}

template<typename T> static bool rdProc(uintptr_t a, T& o) {
    return g_hProc ? P.rdOpen(g_hProc, a, o) : false;
}

static uintptr_t ptrProc(uintptr_t a) { uintptr_t v = 0; rdProc(a, v); return v; }

// ============================ STATE / CONFIG ================================
static uintptr_t g_camMatrix = 0;
static std::vector<std::string> g_log;
static HWND g_gameHwnd = nullptr;
static HWND g_overlayHwnd = nullptr;
static bool g_topmost = false;
static float g_sw = 0.f, g_sh = 0.f;

static bool cfg_open = false;

static bool  cfg_esp        = true;
static bool  cfg_esp_box    = true;
static bool  cfg_esp_name   = true;
static bool  cfg_esp_health = true;
static bool  cfg_esp_dist   = true;
static bool  cfg_esp_self   = false;
static bool  cfg_teamcheck  = true;
static float cfg_box_thick  = 1.6f;

static bool  cfg_w_esp   = false;
static bool  cfg_w_cars  = true;
static bool  cfg_w_vans  = true;
static bool  cfg_w_helis = true;
static float cfg_w_dist  = 400.0f;

static bool  cfg_tb           = true;
static int   cfg_tb_key       = VK_RBUTTON;
static float cfg_tb_delay_ms  = 35.0f;
static float cfg_tb_jitter_ms = 15.0f;
static bool  cfg_tb_onlybox   = true;
static float cfg_tb_maxdist   = 250.0f;
static float cfg_tb_fov       = 60.0f;

static bool  cfg_aim        = false;
static int   cfg_aim_key    = 'F';
static float cfg_smooth     = 0.25f;
static float cfg_a_fov      = 120.0f;
static bool  cfg_fovdraw    = true;
static float cfg_a_maxdist  = 250.0f;
static bool  cfg_humanize   = true;
static float cfg_a_delay_ms = 80.0f;
static int   config_bone    = 0;

static int  cfg_waitkey   = 0;
static bool g_waitRelease = false;
static int  cfg_menu_key  = VK_INSERT;

static std::mt19937 g_rng(GetTickCount64() ^ (uintptr_t)&g_log);

static std::string randTitle() {
    static const char* parts[] = { "Notes", "Calc", "Viewer", "Helper", "Panel", "Tools", "Sync" };
    std::string s = parts[g_rng() % 7];
    s += "-";
    s += std::to_string(10 + g_rng() % 89);
    return s;
}

static void logLine(const char* s) {
    g_log.push_back(s);
    if (g_log.size() > 60) g_log.erase(g_log.begin());
}

static void copyLogToClipboard() {
    std::string out;
    for (auto& l : g_log) { out += l; out += "\r\n"; }
    if (out.empty()) out = "(no log yet - run Find Offsets first)\r\n";

    if (!OpenClipboard(g_overlayHwnd)) return;
    EmptyClipboard();
    HGLOBAL h = GlobalAlloc(GMEM_MOVEABLE, out.size() + 1);
    if (h) {
        void* dst = GlobalLock(h);
        if (dst) { memcpy(dst, out.c_str(), out.size() + 1); GlobalUnlock(h); SetClipboardData(CF_TEXT, h); }
        else GlobalFree(h);
    }
    CloseClipboard();
}

static const char* keyName(int vk) {
    static char buf[32];
    switch (vk) {
        case 0: return "-";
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
        case VK_END: return "END";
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
    void ok(const char* n, uintptr_t v) {
        char b[256]; snprintf(b, sizeof(b), "[OK]   %-24s 0x%llX", n, (unsigned long long)v);
        logLine(b); ++found;
    }
    void guess(const char* n, uintptr_t v) {
        char b[256]; snprintf(b, sizeof(b), "[WARN] %-24s 0x%llX (sig)", n, (unsigned long long)v);
        logLine(b); ++guessed;
    }
    void fail(const char* n, const char* w) {
        char b[256]; snprintf(b, sizeof(b), "[FAIL] %-24s %s", n, w);
        logLine(b); ++failed;
    }
};

static bool matrixPlausible(const float m[16]) {
    if (m[12]!=0.f||m[13]!=0.f||m[14]!=0.f||m[15]!=1.f) return false;
    for (int i=0;i<12;++i) if (!std::isfinite(m[i])||m[i]==0.f) return false;
    return (m[2]<0.f||m[6]<0.f||m[10]<0.f);
}

static uintptr_t scanMatrix(uintptr_t obj, uint32_t span) {
    if (!obj || !g_hProc) return 0;
    static std::vector<float> buf;
    if (buf.size() < span / sizeof(float)) buf.resize(span / sizeof(float));
    SIZE_T g = 0;
    if (!g_ntRead || g_ntRead(g_hProc, (PVOID)obj, buf.data(), span, &g) != 0 || g < 64) return 0;
    int n = (int)(g / sizeof(float));
    for (int i = 0; i + 16 <= n; ++i) {
        float m[16]; memcpy(m, &buf[i], sizeof(m));
        if (!matrixPlausible(m)) continue;
        return obj + (uintptr_t)i * sizeof(float);
    }
    return 0;
}

// ============================ CHAIN =========================================
struct Chain {
    uintptr_t bm=0, bem=0, player=0, chr=0, tf=0;
    int       myTeam = -1;
};
static Chain g_chain;
static int   g_chainCountdown = 0;

static void refreshChain() {
    if (g_chainCountdown > 0 && g_chain.tf) { --g_chainCountdown; return; }
    g_chainCountdown = 10 + (int)(g_rng() % 11);

    uintptr_t gom  = ptrProc(procBase() + GOM_RVA);
    uintptr_t ue   = ptrProc(gom);
    uintptr_t game = ptrProc(ue + OFF_UNITYENTRY_GAME);
    uintptr_t gm   = game ? ptrProc(game + OFF_GAME_GAMEMODEL) : 0;
    uintptr_t bm   = gm   ? ptrProc(gm   + OFF_GAMEMODEL_BM) : 0;
    uintptr_t bem  = bm   ? ptrProc(bm   + OFF_BM_BEM) : 0;
    uintptr_t pl   = bem  ? ptrProc(bem  + OFF_BEM_PLAYER) : 0;
    uintptr_t chr  = pl   ? ptrProc(pl   + OFF_PLAYER_CHAR) : 0;
    uintptr_t tf   = chr  ? ptrProc(chr  + OFF_CHAR_TRANSFORM) : 0;

    if (!tf) { g_chain = {}; g_chainCountdown = 0; return; }

    int team = -1;
    if (chr) rdProc(chr + OFF_CHAR_TEAM, team);

    g_chain = { bm, bem, pl, chr, tf, team };
}

static bool readHealth(uintptr_t chr, float& hp, float& mhp) {
    if (!chr) return false;
    float f1=0.f, f2=0.f;
    bool okf = rdProc(chr + OFF_CHAR_HP, f1) && rdProc(chr + OFF_CHAR_MAXHP, f2);
    if (okf && std::isfinite(f1) && std::isfinite(f2) &&
        f1 > 0.f && f1 < 100000.f && f2 > 0.f && f2 < 100000.f) {
        hp = f1; mhp = f2; return true;
    }
    int i1=0, i2=0;
    bool oki = rdProc(chr + OFF_CHAR_HP, i1) && rdProc(chr + OFF_CHAR_MAXHP, i2);
    if (oki && i1 > 0 && i1 < 100000 && i2 > 0 && i2 < 100000) {
        hp = (float)i1; mhp = (float)i2; return true;
    }
    return false;
}

static void findOffsets() {
    g_log.clear();
    P.detach();
    g_attachThrottled = false;
    g_attachNextTry   = 0;
    if (!ensureProc()) {
        logLine("[FAIL] not attached — see lines above");
        return;
    }
    Report R;

    uintptr_t gom  = ptrProc(procBase() + GOM_RVA);
    uintptr_t ue   = ptrProc(gom);
    uintptr_t game = ptrProc(ue + OFF_UNITYENTRY_GAME);
    if (!game) { R.fail("Game", "0x28 chain failed"); return; }
    R.ok("Game", game);

    uintptr_t gm = ptrProc(game + OFF_GAME_GAMEMODEL);
    uintptr_t bm = gm ? ptrProc(gm + OFF_GAMEMODEL_BM) : 0;
    if (!bm) { R.fail("BattleModel", "0x50 chain failed"); return; }
    R.ok("BattleModel", bm);

    uintptr_t bem = ptrProc(bm + OFF_BM_BEM);
    uintptr_t pl  = bem ? ptrProc(bem + OFF_BEM_PLAYER) : 0;
    if (pl) {
        R.ok("BattleEntitiesModel", bem);
        R.ok("Player[0]", pl);
        uintptr_t chr = ptrProc(pl + OFF_PLAYER_CHAR);
        if (chr) {
            R.ok("BattleCharacterModel[0]", chr);
            float hp=0.f, mhp=0.f;
            if (readHealth(chr, hp, mhp)) {
                char b[128]; snprintf(b, sizeof(b), "[INFO] hp=%.1f / %.1f", hp, mhp); logLine(b);
            }
            int team = -1;
            if (rdProc(chr + OFF_CHAR_TEAM, team) && team >= 0 && team < 16) {
                char b[128]; snprintf(b, sizeof(b), "[INFO] team=%d", team); logLine(b);
            }
        } else R.fail("BattleCharacterModel", "0x20 chain");
    } else R.fail("Player[0]", "chain failed (not in battle?)");

    uintptr_t plist = ptrProc(bem + OFF_BEM_PLAYERS_PTR);
    int pcount = 0; rdProc(bem + OFF_BEM_PLAYERS_CNT, pcount);
    if (plist && pcount > 0 && pcount < MAX_PLAYERS) {
        char b[128]; snprintf(b, sizeof(b), "[INFO] playerlist 0x%llX count=%d",
                              (unsigned long long)plist, pcount);
        logLine(b);
    } else R.fail("PlayerList", "null or bad count");

    uintptr_t cars  = ptrProc(bm + OFF_BM_CARS);
    uintptr_t vans  = ptrProc(bm + OFF_BM_VANS);
    uintptr_t helis = ptrProc(bm + OFF_BM_HELIS);
    if (cars)  R.guess("Cars[]",  cars);  else R.fail("Cars[]", "null");
    if (vans)  R.guess("Vans[]",  vans);  else R.fail("Vans[]", "null");
    if (helis) R.guess("Helis[]", helis); else R.fail("Helis[]", "null");

    struct Cand { const char* name; uintptr_t obj; };
    std::vector<Cand> cands;
    if (uintptr_t cam = ptrProc(bm + OFF_BM_CAMERA)) cands.push_back({"BattleCameraModel", cam});
    if (uintptr_t up = ptrProc(game + OFF_GAME_UPDATERS)) {
        for (int i = 0; i < 16; ++i) {
            uintptr_t u = ptrProc(up + 0x20 + i * 8);
            if (!u) break;
            if (uintptr_t cu = ptrProc(u + OFF_BU_CAMUPDATER)) cands.push_back({"BattleCameraUpdater", cu});
            if (uintptr_t v  = ptrProc(u + 0x2E8))            cands.push_back({"BattleUpdater._view", v});
        }
    }
    g_camMatrix = 0;
    for (auto& c : cands) {
        if (uintptr_t m = scanMatrix(c.obj, 0x600)) { g_camMatrix = m; R.guess(c.name, m); break; }
    }
    if (!g_camMatrix) R.fail("CameraMatrix", "no view-projection found");

    char s[128]; snprintf(s, sizeof(s), "[DONE] found=%d guessed=%d failed=%d",
                          R.found, R.guessed, R.failed);
    logLine(s);
}

// ============================ PROJECTION ====================================
struct Proj { float sx=0, sy=0; bool onScreen=false; };
static Proj worldToScreen(const float m[16], float wx, float wy, float wz, float sw, float sh) {
    Proj r;
    float x = wx*m[0] + wy*m[1] + wz*m[2]  + m[3];
    float y = wx*m[4] + wy*m[5] + wz*m[6]  + m[7];
    float w = wx*m[12]+ wy*m[13]+ wz*m[14] + m[15];
    if (w <= 0.001f) return r;
    r.sx = (sw * 0.5f) + (sw * 0.5f) * (x / w);
    // if boxes render upside-down, flip the sign on this line
    r.sy = (sh * 0.5f) - (sh * 0.5f) * (y / w);
    r.onScreen = (r.sx > -1000 && r.sx < sw + 1000 && r.sy > -1000 && r.sy < sh + 1000);
    return r;
}

struct Box { bool valid=false; float x0=0,y0=0,x1=0,y1=0,dist=0; };
static Box g_lastPlayerBox;
static void invalidatePlayerBox() { g_lastPlayerBox = Box{}; }

// ============================ ESP ===========================================
static void drawPlayerEsp(ImDrawList* dl, float sw, float sh) {
    g_lastPlayerBox.valid = false;
    if (!cfg_esp || !g_camMatrix) return;

    refreshChain();
    if (!g_chain.bm || !g_hProc) return;
    float m[16];
    if (!P.rdOpen(g_hProc, g_camMatrix, m)) return;

    uintptr_t plist = 0; int pcount = 0;
    if (!P.rdOpen(g_hProc, g_chain.bem + OFF_BEM_PLAYERS_PTR, plist) ||
        !P.rdOpen(g_hProc, g_chain.bem + OFF_BEM_PLAYERS_CNT, pcount) ||
        !plist || pcount <= 0 || pcount > MAX_PLAYERS) { plist = 0; pcount = 0; }

    struct Ent { float pos[3]; uintptr_t chr; int team; float hp; float mhp; bool hasHealth; };
    std::vector<Ent> ents;
    auto pushFrom = [&](uintptr_t playerPtr, bool isLocal) {
        if (!playerPtr) return;
        if (isLocal && !cfg_esp_self) return;
        uintptr_t chr = ptrProc(playerPtr + OFF_PLAYER_CHAR);
        if (!chr) return;
        uintptr_t tf = ptrProc(chr + OFF_CHAR_TRANSFORM);
        if (!tf) return;
        Ent e{};
        if (!P.rdOpen(g_hProc, tf + 0x10, e.pos)) return;
        e.chr = chr; e.team = -1;
        P.rdOpen(g_hProc, chr + OFF_CHAR_TEAM, e.team);
        e.hp = 0.f; e.mhp = 0.f; e.hasHealth = false;
        if (cfg_esp_health) e.hasHealth = readHealth(chr, e.hp, e.mhp);
        if (!isLocal && cfg_teamcheck && g_chain.myTeam >= 0 && e.team == g_chain.myTeam) return;
        ents.push_back(e);
    };

    if (plist && pcount > 0) {
        for (int i = 0; i < pcount && (int)ents.size() < MAX_PLAYERS; ++i) {
            uintptr_t pp = ptrProc(plist + (uintptr_t)i * 8);
            if (!pp) continue;
            pushFrom(pp, false);
        }
    }
    if (ents.empty() && g_chain.player) pushFrom(g_chain.player, true);

    if (ents.empty()) return;

    float bestDist = 1e9f;
    Box   bestBox{};

    for (auto& e : ents) {
        Proj p = worldToScreen(m, e.pos[0], e.pos[1], e.pos[2], sw, sh);
        if (!p.onScreen) continue;

        float hw = 30.f, hh = 60.f;
        float x0 = p.sx - hw, y0 = p.sy - hh, x1 = p.sx + hw, y1 = p.sy + hh;
        float dist = std::fabs(e.pos[2]);

        if (cfg_esp_box)
            dl->AddRect(ImVec2(x0,y0), ImVec2(x1,y1), IM_COL32(168,85,247,230), 0.f, 0, cfg_box_thick);
        if (cfg_esp_name)
            dl->AddText(ImVec2(x0, y0-16), IM_COL32(255,255,255,255), "PLAYER");

        if (cfg_esp_health) {
            dl->AddRectFilled(ImVec2(x0-7,y0), ImVec2(x0-3, y1), IM_COL32(0,0,0,160));
            if (e.hasHealth && e.mhp > 0.f) {
                float frac = e.hp / e.mhp; if (frac > 1.f) frac = 1.f;
                dl->AddRectFilled(ImVec2(x0-7, y1 - (y1-y0)*frac),
                                  ImVec2(x0-3, y1), IM_COL32(168,85,247,220));
            }
        }
        if (cfg_esp_dist) {
            char d[32]; snprintf(d, sizeof(d), "%dm", (int)dist);
            dl->AddText(ImVec2(x0, y1+2), IM_COL32(205,180,255,220), d);
        }

        if (dist < bestDist) {
            bestDist = dist;
            bestBox.valid = true;
            bestBox.x0 = x0; bestBox.y0 = y0; bestBox.x1 = x1; bestBox.y1 = y1;
            bestBox.dist = dist;
        }
    }
    g_lastPlayerBox = bestBox;
}

static void drawWorldEsp(ImDrawList* dl, float sw, float sh) {
    if (!cfg_w_esp || !g_camMatrix) return;
    refreshChain();
    if (!g_chain.bm || !g_hProc) return;
    float m[16];
    if (!P.rdOpen(g_hProc, g_camMatrix, m)) return;

    struct Arr { uint32_t off; bool on; const char* name; uint32_t col; };
    Arr arrs[3] = {
        { OFF_BM_CARS,  cfg_w_cars,  "CAR",  IM_COL32(168,85,247,220) },
        { OFF_BM_VANS,  cfg_w_vans,  "VAN",  IM_COL32(176,110,255,220) },
        { OFF_BM_HELIS, cfg_w_helis, "HELI", IM_COL32(190,140,255,220) },
    };
    for (auto& a : arrs) {
        if (!a.on) continue;
        uintptr_t arr = ptrProc(g_chain.bm + a.off);
        if (!arr) continue;
        for (int i = 0; i < MAX_WORLD_ENTITIES; ++i) {
            uintptr_t ent = ptrProc(arr + (uintptr_t)i * 8);
            if (!ent) break;
            uintptr_t tf = ptrProc(ent + OFF_VEHICLE_TF);
            if (!tf) continue;
            float pos[3]{};
            if (!P.rdOpen(g_hProc, tf + 0x10, pos)) continue;
            if (std::fabs(pos[2]) > cfg_w_dist) continue;
            Proj p = worldToScreen(m, pos[0], pos[1], pos[2], sw, sh);
            if (!p.onScreen) continue;
            dl->AddRect(ImVec2(p.sx-18, p.sy-18), ImVec2(p.sx+18, p.sy+18), a.col, 0.f, 0, 1.4f);
            dl->AddText(ImVec2(p.sx-18, p.sy-34), a.col, a.name);
        }
    }
}

static void drawFov(ImDrawList* dl, float sw, float sh) {
    if (!cfg_fovdraw) return;
    dl->AddCircle(ImVec2(sw * 0.5f, sh * 0.5f), cfg_a_fov, IM_COL32(168,85,247,150), 64, 1.6f);
}

// ============================ AIM ===========================================
static DWORD g_tbNextClick = 0;

static void doTriggerbot() {
    if (!cfg_tb || !cfg_tb_key || !keyDown(cfg_tb_key)) return;
    if (!cfg_esp) { g_tbNextClick = GetTickCount(); return; }
    if (!g_lastPlayerBox.valid) return;
    if (g_lastPlayerBox.dist > cfg_tb_maxdist) return;

    float cx = g_sw * 0.5f, cy = g_sh * 0.5f;
    bool inBox = cx >= g_lastPlayerBox.x0 && cx <= g_lastPlayerBox.x1 &&
                 cy >= g_lastPlayerBox.y0 && cy <= g_lastPlayerBox.y1;
    if (!inBox && cfg_tb_onlybox) return;

    float dx = (g_lastPlayerBox.x0 + g_lastPlayerBox.x1) * 0.5f - cx;
    float dy = (g_lastPlayerBox.y0 + g_lastPlayerBox.y1) * 0.5f - cy;
    if (std::sqrt(dx*dx + dy*dy) > cfg_tb_fov && cfg_tb_onlybox) return;

    DWORD now = GetTickCount();
    if (now < g_tbNextClick) return;

    int base   = (int)cfg_tb_delay_ms;
    int jitter = (int)cfg_tb_jitter_ms;
    int rnd    = jitter ? (int)(g_rng() % (jitter * 2 + 1)) - jitter : 0;
    int delay  = base + rnd;
    if (delay < 5) delay = 5;
    g_tbNextClick = now + (DWORD)delay;

    INPUT in[2]{};
    in[0].type = INPUT_MOUSE;
    in[0].mi.dwFlags   = MOUSEEVENTF_LEFTDOWN;
    in[0].mi.mouseData = 0;
    in[1].type = INPUT_MOUSE;
    in[1].mi.dwFlags   = MOUSEEVENTF_LEFTUP;
    in[1].mi.mouseData = 0;
    SendInput(2, in, sizeof(INPUT));

    if (cfg_humanize && (g_rng() % 100) < 5) g_tbNextClick = now + (DWORD)(delay + 40);
}

static DWORD g_aimStart = 0;

static void doSmoothAimbot() {
    if (!cfg_aim || !cfg_aim_key || !keyDown(cfg_aim_key)) { g_aimStart = 0; return; }
    if (!cfg_esp) { g_aimStart = 0; return; }
    if (!g_lastPlayerBox.valid) return;
    if (g_lastPlayerBox.dist > cfg_a_maxdist) return;

    float cx = g_sw * 0.5f, cy = g_sh * 0.5f;
    float tx = (g_lastPlayerBox.x0 + g_lastPlayerBox.x1) * 0.5f;
    float ty = (config_bone == 0) ? g_lastPlayerBox.y0 + 20.f
                                  : (g_lastPlayerBox.y0 + g_lastPlayerBox.y1) * 0.5f;

    float dx = tx - cx, dy = ty - cy;
    float fovr = std::sqrt(dx*dx + dy*dy);
    if (fovr > cfg_a_fov) return;

    DWORD now = GetTickCount();
    if (g_aimStart == 0) g_aimStart = now;
    if (now - g_aimStart < (DWORD)cfg_a_delay_ms) return;

    float factor = cfg_smooth;
    if (cfg_humanize) factor += ((float)(g_rng() % 100) / 100.f - 0.5f) * 0.10f;
    if (factor < 0.02f) factor = 0.02f;
    if (factor > 0.95f) factor = 0.95f;

    float mx = dx * factor, my = dy * factor;
    if (cfg_humanize) { mx += (float)((int)(g_rng() % 3) - 1); my += (float)((int)(g_rng() % 3) - 1); }

    INPUT in{}; in.type = INPUT_MOUSE;
    in.mi.dx = (LONG)mx; in.mi.dy = (LONG)my;
    in.mi.dwFlags = MOUSEEVENTF_MOVE;
    SendInput(1, &in, sizeof(INPUT));
}

// ============================ TOPMOST / BOUNDS ==============================
static HWND findGameWindow() {
    HWND found = nullptr;
    if (!P.pid) return nullptr;
    EnumWindows([](HWND h, LPARAM lp) -> BOOL {
        DWORD pid = 0; GetWindowThreadProcessId(h, &pid);
        if (pid && pid == P.pid && IsWindowVisible(h)) { *(HWND*)lp = h; return FALSE; }
        return TRUE;
    }, (LPARAM)&found);
    return found;
}

static void updateTopmost() {
    if (!g_overlayHwnd) return;
    if (g_gameHwnd && !IsWindow(g_gameHwnd)) g_gameHwnd = nullptr;
    if (!g_gameHwnd) g_gameHwnd = findGameWindow();
    bool shouldBe = (g_gameHwnd && GetForegroundWindow() == g_gameHwnd) || cfg_open;
    if (shouldBe == g_topmost) return;
    SetWindowPos(g_overlayHwnd, shouldBe ? HWND_TOPMOST : HWND_NOTOPMOST,
                 0,0,0,0, SWP_NOMOVE|SWP_NOSIZE|SWP_NOACTIVATE);
    g_topmost = shouldBe;
}

static void updateBounds() {
    if (!g_overlayHwnd) return;
    if (g_gameHwnd && !IsWindow(g_gameHwnd)) g_gameHwnd = nullptr;
    if (!g_gameHwnd) g_gameHwnd = findGameWindow();
    if (!g_gameHwnd) return;
    RECT rc{};
    if (!GetClientRect(g_gameHwnd, &rc)) return;
    POINT tl{ rc.left, rc.top }, br{ rc.right, rc.bottom };
    ClientToScreen(g_gameHwnd, &tl);
    ClientToScreen(g_gameHwnd, &br);
    int w = br.x - tl.x, h = br.y - tl.y;
    if (w <= 0 || h <= 0) return;

    g_sw = (float)w;
    g_sh = (float)h;

    RECT cur{}; GetWindowRect(g_overlayHwnd, &cur);
    if (cur.left == tl.x && cur.top == tl.y &&
        cur.right - cur.left == w && cur.bottom - cur.top == h) return;
    SetWindowPos(g_overlayHwnd, nullptr, tl.x, tl.y, w, h, SWP_NOZORDER|SWP_NOACTIVATE);
}

// ============================ GENGAR SPRITE =================================
static ID3D11ShaderResourceView* g_gengarTex = nullptr;

static const char* GENGAR_MAP[24] = {
    "........................",
    "..PP..............PP....",
    "..PPP............PPP....",
    "...PPP..........PPP.....",
    "....PPP........PPP......",
    ".....PPPPPPPPPPPP.......",
    "...PPPPPPPPPPPPPPPP.....",
    "..PHPHPPHHPPHHPPPHPP....",
    "..PPHHPPPPPPPPPPHHPP....",
    "..PPHRRPPPPPPPRRPHPP....",
    "..PPRRRWPPPPPRRWWPP.....",
    "..PPPRRRPPPPPRRRPP......",
    "...PPPPPPPPPPPPPP.......",
    "...PGGGGGGGGGGGGP.......",
    "...PGGWGWGWGWGWGP.......",
    "...PGGGGGGGGGGGGP.......",
    "....DDDDDDDDDDDD........",
    ".....DDDDDDDDDD.........",
    "......DDDDDDDD..........",
    ".......DDDDDD...........",
    "........DDDD............",
    ".........DD.............",
    "........................",
    "........................",
};

static void makeGengarTexture(ID3D11Device* dev) {
    const int S = 24;
    unsigned char px[S*S*4] = {};

    auto col = [](char c, unsigned char& r, unsigned char& g, unsigned char& b, unsigned char& a) {
        a = 255;
        switch (c) {
            case 'P': r= 82; g= 44; b=118; break;
            case 'H': r=132; g= 82; b=176; break;
            case 'D': r= 50; g= 26; b= 76; break;
            case 'R': r=226; g= 44; b= 44; break;
            case 'W': r=255; g=255; b=255; break;
            case 'G': r=234; g=234; b=244; break;
            default:  r=  0; g=  0; b=  0; a=  0; break;
        }
    };

    for (int y = 0; y < S; ++y) {
        const char* row = GENGAR_MAP[y];
        for (int x = 0; x < S && row[x]; ++x) {
            unsigned char r,g,b,a;
            col(row[x], r,g,b,a);
            int i = (y * S + x) * 4;
            px[i]=r; px[i+1]=g; px[i+2]=b; px[i+3]=a;
        }
    }

    D3D11_TEXTURE2D_DESC td{};
    td.Width = S; td.Height = S; td.MipLevels = 1; td.ArraySize = 1;
    td.Format = DXGI_FORMAT_R8G8B8A8_UNORM;
    td.SampleDesc.Count = 1;
    td.Usage = D3D11_USAGE_DEFAULT;
    td.BindFlags = D3D11_BIND_SHADER_RESOURCE;

    D3D11_SUBRESOURCE_DATA sd2{ px, S*4, 0 };
    ID3D11Texture2D* tex = nullptr;
    if (FAILED(dev->CreateTexture2D(&td, &sd2, &tex))) return;

    D3D11_SHADER_RESOURCE_VIEW_DESC sv{};
    sv.Format = td.Format;
    sv.ViewDimension = D3D11_SRV_DIMENSION_TEXTURE2D;
    sv.Texture2D.MipLevels = 1;
    dev->CreateShaderResourceView(tex, &sv, &g_gengarTex);
    tex->Release();
}

// ============================ ANIMATION SYSTEM ==============================
static std::unordered_map<ImGuiID, float> g_anim;

static float lerpf(float a, float b, float t) { return a + (b - a) * t; }

static float animLerp(ImGuiID id, float target, float speed, float dt) {
    float& cur = g_anim[id];
    cur = lerpf(cur, target, 1.f - expf(-speed * dt));
    if (fabsf(cur - target) < 0.0005f) cur = target;
    return cur;
}

static ImU32 colA(ImU32 c, float a) {
    ImU32 base = (c >> IM_COL32_A_SHIFT) & 0xFF;
    ImU32 na = (ImU32)(base * a);
    return (c & ~IM_COL32_A_MASK) | (na << IM_COL32_A_SHIFT);
}

// ============================ THEME =========================================
static void ApplyWraithTheme() {
    ImGuiStyle& s = ImGui::GetStyle();
    ImVec4* c = s.Colors;
    s.WindowRounding = 24.f; s.ChildRounding = 16.f; s.FrameRounding = 10.f;
    s.PopupRounding = 10.f;  s.ScrollbarRounding = 10.f; s.GrabRounding = 10.f;
    s.WindowPadding = ImVec2(0, 0);
    s.FramePadding  = ImVec2(10, 6);
    s.ItemSpacing   = ImVec2(8, 8);
    s.WindowBorderSize = 0.f;
    s.ScrollbarSize = 6.f;
    c[ImGuiCol_Text]     = ImVec4(0.95f,0.95f,0.96f,1.f);
    c[ImGuiCol_WindowBg] = ImVec4(0.055f,0.055f,0.063f,1.f);
    c[ImGuiCol_ChildBg]  = ImVec4(0.080f,0.080f,0.086f,1.f);
    c[ImGuiCol_SliderGrab]        = ImVec4(0.659f,0.333f,0.969f,1.f);
    c[ImGuiCol_SliderGrabActive]  = ImVec4(0.757f,0.478f,1.0f,1.f);
    c[ImGuiCol_Button]            = ImVec4(0.110f,0.110f,0.125f,1.f);
    c[ImGuiCol_ButtonHovered]     = ImVec4(0.208f,0.141f,0.349f,1.f);
    c[ImGuiCol_ButtonActive]      = ImVec4(0.659f,0.333f,0.969f,1.f);
}

// ============================ KEY CAPTURE ===================================
static void updateKeyCapture() {
    if (!cfg_waitkey) return;

    if (g_waitRelease) {
        bool anyDown = keyDown(VK_LBUTTON) || keyDown(VK_RBUTTON) || keyDown(VK_MBUTTON);
        if (anyDown) return;
        g_waitRelease = false;
    }

    for (int k = 1; k < 256; ++k) {
        if (GetAsyncKeyState(k) & 0x8000) {
            switch (cfg_waitkey) {
                case 1: cfg_menu_key = k; break;
                case 4: cfg_tb_key   = k; break;
                case 5: cfg_aim_key  = k; break;
            }
            cfg_waitkey = 0; return;
        }
    }
}

// ============================ CUSTOM WIDGETS ================================
static void PillToggle(const char* id, float w, float h, bool* v) {
    ImDrawList* dl = ImGui::GetWindowDrawList();
    ImVec2 p = ImGui::GetCursorScreenPos();
    bool clicked = ImGui::InvisibleButton(id, ImVec2(w,h), ImGuiButtonFlags_MouseButtonLeft);
    bool hovered = ImGui::IsItemHovered();
    if (clicked) *v = !*v;

    float dt = ImGui::GetIO().DeltaTime;
    float t = animLerp(ImGui::GetID(id), *v ? 1.f : 0.f, 22.f, dt);
    ImU32 track = (*v) ? IM_COL32(168,85,247,255)
                       : (hovered ? IM_COL32(62,62,70,255) : IM_COL32(38,38,42,255));
    dl->AddRectFilled(p, ImVec2(p.x+w, p.y+h), track, h*0.5f);
    float r = h*0.5f - 2.f;
    float tx = lerpf(p.x+h*0.5f, p.x+w-h*0.5f, t);
    dl->AddCircleFilled(ImVec2(tx, p.y+h*0.5f), r, IM_COL32(255,255,255,255));
}

static bool SliderFloatC(const char* id, float* v, float vmin, float vmax, const char* fmt, float w) {
    if (w <= 0.f) w = 120.f;
    ImDrawList* dl = ImGui::GetWindowDrawList();
    ImVec2 p = ImGui::GetCursorScreenPos();
    float h = 34.f;
    bool changed = ImGui::InvisibleButton(id, ImVec2(w,h), ImGuiButtonFlags_MouseButtonLeft);
    bool active  = ImGui::IsItemActive();
    bool hovered = ImGui::IsItemHovered();

    if (active) {
        float mx = ImGui::GetIO().MousePos.x;
        float t  = (mx - (p.x + 18.f)) / (w - 36.f);
        if (t < 0.f) t = 0.f;
        if (t > 1.f) t = 1.f;
        *v = vmin + t * (vmax - vmin);
        changed = true;
    }

    float dt = ImGui::GetIO().DeltaTime;
    float targetT = (vmax > vmin) ? (*v - vmin) / (vmax - vmin) : 0.f;
    if (targetT < 0.f) targetT = 0.f;
    if (targetT > 1.f) targetT = 1.f;
    float aT = animLerp(ImGui::GetID(id), targetT, active ? 30.f : 16.f, dt);

    dl->AddRectFilled(p, ImVec2(p.x+w, p.y+h), IM_COL32(28,28,32,255), h*0.5f);
    float fillW = lerpf(0.f, w, aT);
    if (active) dl->AddRectFilled(p, ImVec2(p.x+w, p.y+h), IM_COL32(168,85,247,40), h*0.5f);
    dl->AddRectFilled(p, ImVec2(p.x+fillW, p.y+h), IM_COL32(168,85,247,255), h*0.5f);

    char buf[64];
    snprintf(buf, sizeof(buf), fmt, *v);
    ImVec2 ts = ImGui::CalcTextSize(buf);
    dl->AddText(ImVec2(p.x+w-ts.x-14, p.y+(h-ts.y)*0.5f), IM_COL32(255,255,255,255), buf);

    if (hovered || active)
        dl->AddCircleFilled(ImVec2(p.x+fillW, p.y+h*0.5f), active ? 7.f : 5.f, IM_COL32(255,255,255,240));

    return changed;
}

// ============================ SIDEBAR =======================================
static int g_selTab  = 0;
static int g_selFeat = 0;
static const char* kTabs[]    = { "Combat", "Visuals", "World", "Input", "Offsets" };
static const char* kTabSubs[] = { "aim / trigger", "boxes / health", "cars / vans", "keybinds", "live chain" };
static int kNumTabs = 5;

static void Sidebar(float x, float y, float w, float h, float alpha) {
    ImDrawList* dl = ImGui::GetWindowDrawList();
    ImU32 cardBg = colA(IM_COL32(20,20,22,255), alpha);
    ImU32 border = colA(IM_COL32(34,34,37,255), alpha);
    dl->AddRectFilled(ImVec2(x,y), ImVec2(x+w,y+h), cardBg, 16.f);
    dl->AddRect(ImVec2(x,y), ImVec2(x+w,y+h), border, 16.f);

    if (g_gengarTex) {
        dl->AddCircleFilled(ImVec2(x+34, y+44), 22.f, colA(IM_COL32(168,85,247,50), alpha));
        dl->AddImage((ImTextureID)g_gengarTex, ImVec2(x+16, y+26), ImVec2(x+52, y+62));
    }
    dl->AddText(ImVec2(x+64, y+26), colA(IM_COL32(255,255,255,255), alpha), "Wraith Services");
    dl->AddText(ImVec2(x+64, y+46), colA(IM_COL32(85,85,90,255), alpha), "overlay / v5");

    float pillY = animLerp(ImGui::GetID("##tabpill"), (float)g_selTab, 20.f, ImGui::GetIO().DeltaTime);
    float tabH = 48.f, top = y + 96.f;
    dl->AddRectFilled(ImVec2(x+8, top + pillY*tabH + 6.f),
                      ImVec2(x+w-8, top + pillY*tabH + tabH - 6.f),
                      colA(IM_COL32(34,24,48,255), alpha), 12.f);

    ImGui::PushStyleVar(ImGuiStyleVar_ItemSpacing, ImVec2(0, 0));
    ImGui::SetCursorScreenPos(ImVec2(x+8, top));
    for (int i = 0; i < kNumTabs; ++i) {
        ImGui::PushID(i);
        if (ImGui::InvisibleButton("##side", ImVec2(w-16, tabH))) {
            if (g_selTab != i) g_selFeat = -1;
            g_selTab = i;
        }
        ImGui::PopID();
        float ry = top + i*tabH;
        if (ry + tabH <= y + h) {
            ImVec4 inside(x+22, ry+14, x+w-20, ry+tabH-14);
            bool act = i == g_selTab;
            dl->AddText(ImVec2(inside.x, inside.y),
                        act ? colA(IM_COL32(255,255,255,255), alpha) : colA(IM_COL32(85,85,90,255), alpha), kTabs[i]);
            dl->AddText(ImVec2(inside.x, inside.y+18),
                        act ? colA(IM_COL32(200,180,240,220), alpha) : colA(IM_COL32(55,55,60,255), alpha), kTabSubs[i]);
        }
    }
    ImGui::PopStyleVar();

    ImGui::SetCursorScreenPos(ImVec2(x, y));
    ImGui::Dummy(ImVec2(w, h));
}

// ============================ MODULE ROW ====================================
static void ModuleRow(float x, float y, float w, float h, const char* title, const char* desc,
                      bool* v, int idx, bool isActive) {
    ImDrawList* dl = ImGui::GetWindowDrawList();
    float dt = ImGui::GetIO().DeltaTime;
    char idb[32]; snprintf(idb, sizeof(idb), "row%d", idx);
    ImGuiID rid = ImGui::GetID(idb);

    ImGui::SetCursorScreenPos(ImVec2(x, y));
    if (ImGui::InvisibleButton(idb, ImVec2(w - 70.f, h))) g_selFeat = idx;
    bool hovered = ImGui::IsItemHovered();

    float hov = animLerp(rid, hovered ? 1.f : 0.f, 20.f, dt);
    dl->AddRectFilled(ImVec2(x,y), ImVec2(x+w,y+h), IM_COL32(26,26,29,255), 14.f);
    if (hov > 0.01f)
        dl->AddRectFilled(ImVec2(x,y), ImVec2(x+w,y+h), colA(IM_COL32(40,40,46,255), hov), 14.f);

    float actT = animLerp(rid ^ 0x9E37, isActive ? 1.f : 0.f, 20.f, dt);
    if (actT > 0.01f) {
        dl->AddRectFilledMultiColor(ImVec2(x,y), ImVec2(x+w,y+h),
            colA(IM_COL32(48,28,90,255), actT), colA(IM_COL32(68,40,128,255), actT),
            colA(IM_COL32(68,40,128,255), actT), colA(IM_COL32(48,28,90,255), actT));
        dl->AddRect(ImVec2(x,y), ImVec2(x+w,y+h), colA(IM_COL32(120,72,200,255), actT), 14.f);
    }
    dl->AddText(ImVec2(x+16, y+10), IM_COL32(245,245,250,255), title);
    dl->AddText(ImVec2(x+16, y+30), IM_COL32(130,138,152,255), desc);

    if (v) {
        ImGui::SetCursorScreenPos(ImVec2(x+w-56, y+h*0.5f-10.f));
        char tid[32]; snprintf(tid, sizeof(tid), "tg%d", idx);
        PillToggle(tid, 40.f, 20.f, v);
    }
    ImGui::SetCursorScreenPos(ImVec2(x, y));
    ImGui::Dummy(ImVec2(w, h));
}

static void ValueRow(float x, float y, float w, float h, const char* title, const char* desc,
                     const char* val, int idx, bool isActive) {
    ImDrawList* dl = ImGui::GetWindowDrawList();
    float dt = ImGui::GetIO().DeltaTime;
    char idb[32]; snprintf(idb, sizeof(idb), "row%d", idx);
    ImGuiID rid = ImGui::GetID(idb);

    ImGui::SetCursorScreenPos(ImVec2(x, y));
    if (ImGui::InvisibleButton(idb, ImVec2(w - 70.f, h))) g_selFeat = idx;
    bool hovered = ImGui::IsItemHovered();

    float hov = animLerp(rid, hovered ? 1.f : 0.f, 20.f, dt);
    dl->AddRectFilled(ImVec2(x,y), ImVec2(x+w,y+h), IM_COL32(26,26,29,255), 14.f);
    if (hov > 0.01f)
        dl->AddRectFilled(ImVec2(x,y), ImVec2(x+w,y+h), colA(IM_COL32(40,40,46,255), hov), 14.f);

    float actT = animLerp(rid ^ 0x9E37, isActive ? 1.f : 0.f, 20.f, dt);
    if (actT > 0.01f)
        dl->AddRect(ImVec2(x,y), ImVec2(x+w,y+h), colA(IM_COL32(120,72,200,255), actT), 14.f);

    dl->AddText(ImVec2(x+16, y+10), IM_COL32(245,245,250,255), title);
    dl->AddText(ImVec2(x+16, y+30), IM_COL32(130,138,152,255), desc);

    ImVec2 tsz = ImGui::CalcTextSize(val);
    dl->AddRectFilled(ImVec2(x+w-14-tsz.x-16, y+16), ImVec2(x+w-14, y+h-16),
                      IM_COL32(34,34,38,255), 8.f);
    dl->AddText(ImVec2(x+w-14-tsz.x-8, y+22),
                isActive ? IM_COL32(190,140,255,255) : IM_COL32(150,150,156,255), val);

    ImGui::SetCursorScreenPos(ImVec2(x, y));
    ImGui::Dummy(ImVec2(w, h));
}

// ============================ CENTER ========================================
static int g_prevSelFeat = -1;

static void Center(float x, float y, float w, float h) {
    ImDrawList* dl = ImGui::GetWindowDrawList();
    dl->AddRectFilled(ImVec2(x,y), ImVec2(x+w,y+h), IM_COL32(20,20,22,255), 16.f);
    dl->AddRect(ImVec2(x,y), ImVec2(x+w,y+h), IM_COL32(34,34,37,255), 16.f);

    dl->AddCircleFilled(ImVec2(x+22, y+24), 5.f, IM_COL32(168,85,247,255));
    dl->AddText(ImVec2(x+36, y+16), IM_COL32(200,200,210,255), kTabs[g_selTab]);
    dl->AddLine(ImVec2(x+w-26, y+20), ImVec2(x+w-18, y+28), IM_COL32(120,120,130,255), 2.f);
    dl->AddLine(ImVec2(x+w-26, y+28), ImVec2(x+w-18, y+20), IM_COL32(120,120,130,255), 2.f);

    float rx = x+14, rw = w-28, ry = y+52;
    float rh = 72.f;
    float bottom = y + h - 10.f;

    int idx = 0;
    auto row = [&](const char* t, const char* d, bool* v, bool act) {
        if (ry + rh <= bottom) ModuleRow(rx, ry, rw, rh, t, d, v, g_selTab*100 + idx, act);
        ry += rh + 8.f; ++idx;
    };
    switch (g_selTab) {
        case 0:
            row("Aimbot",     "smooth aim on key",       &cfg_aim,      g_selFeat == g_selTab*100+0);
            row("Triggerbot", "auto-fire on target",     &cfg_tb,       g_selFeat == g_selTab*100+1);
            row("Humanize",   "randomized delay+jitter", &cfg_humanize, g_selFeat == g_selTab*100+2);
            row("FOV Circle", "draw aim fov",            &cfg_fovdraw,  g_selFeat == g_selTab*100+3);
            break;
        case 1:
            row("Enable ESP", "master toggle",           &cfg_esp,       g_selFeat == g_selTab*100+0);
            row("Box",        "bounding box",            &cfg_esp_box,   g_selFeat == g_selTab*100+1);
            row("Health",     "hp bar from character",   &cfg_esp_health,g_selFeat == g_selTab*100+2);
            row("Name",       "PLAYER label",            &cfg_esp_name,  g_selFeat == g_selTab*100+3);
            row("Distance",   "meters below box",        &cfg_esp_dist,  g_selFeat == g_selTab*100+4);
            row("Team Check", "skip teammates",          &cfg_teamcheck, g_selFeat == g_selTab*100+5);
            row("Show Self",  "draw local player",       &cfg_esp_self,  g_selFeat == g_selTab*100+6);
            break;
        case 2:
            row("World ESP", "master toggle",  &cfg_w_esp,   g_selFeat == g_selTab*100+0);
            row("Cars",      "vehicle array",  &cfg_w_cars,  g_selFeat == g_selTab*100+1);
            row("Vans",      "vehicle array",  &cfg_w_vans,  g_selFeat == g_selTab*100+2);
            row("Helis",     "vehicle array",  &cfg_w_helis, g_selFeat == g_selTab*100+3);
            break;
        case 3:
            row("Triggerbot key", "bind key", nullptr, g_selFeat == g_selTab*100+0);
            row("Aimbot key",     "bind key", nullptr, g_selFeat == g_selTab*100+1);
            row("Menu key",       "toggle ui", nullptr, g_selFeat == g_selTab*100+2);
            break;
        case 4: {
            int fidx = g_selTab*100 + idx;
            row("Find Offsets", "scan live chain", nullptr, g_selFeat == fidx);
            bool clicked = (g_selFeat == fidx && g_prevSelFeat != fidx);
            if (clicked) findOffsets();

            int cidx = g_selTab*100 + idx;
            if (ry + rh <= bottom) {
                ValueRow(rx, ry, rw, rh, "Camera Matrix", "view-projection",
                         g_camMatrix ? "set" : "none", cidx, g_selFeat == cidx);
                ry += rh + 8.f; ++idx;
            }
            int chidx = g_selTab*100 + idx;
            if (ry + rh <= bottom) {
                ValueRow(rx, ry, rw, rh, "Chain", "battle model",
                         g_chain.bm ? "set" : "none", chidx, g_selFeat == chidx);
                ry += rh + 8.f; ++idx;
            }
            break;
        }
    }
    g_prevSelFeat = g_selFeat;

    ImGui::SetCursorScreenPos(ImVec2(x, y));
    ImGui::Dummy(ImVec2(w, h));
}

// ============================ RIGHT =========================================
static void Right(float x, float y, float w, float h) {
    ImDrawList* dl = ImGui::GetWindowDrawList();
    float topH = h * 0.62f;
    float botY = y + topH + 12.f, botH = y + h - botY;

    dl->AddRectFilled(ImVec2(x,y), ImVec2(x+w,y+topH), IM_COL32(20,20,22,255), 16.f);
    dl->AddRect(ImVec2(x,y), ImVec2(x+w,y+topH), IM_COL32(34,34,37,255), 16.f);
    dl->AddText(ImVec2(x+16, y+14), IM_COL32(130,138,152,255), "Settings");

    float sw_ = w - 28.f;
    if (sw_ < 40.f) sw_ = 40.f;

    ImGui::SetCursorScreenPos(ImVec2(x+14, y+44));
    float childH = topH - 54.f;
    if (childH < 40.f) childH = 40.f;
    ImGui::BeginChild("##settings", ImVec2(sw_, childH), false,
                      ImGuiWindowFlags_NoScrollbar | ImGuiWindowFlags_NoBackground);
    switch (g_selTab) {
        case 0:
            ImGui::TextUnformatted("Smooth");    SliderFloatC("##smooth", &cfg_smooth, 0.05f, 1.f, "%.2f", sw_);
            ImGui::TextUnformatted("Aim FOV");   SliderFloatC("##afov", &cfg_a_fov, 20.f, 400.f, "%.0f", sw_);
            ImGui::TextUnformatted("Aim dist");  SliderFloatC("##adist", &cfg_a_maxdist, 20.f, 800.f, "%.0f", sw_);
            ImGui::TextUnformatted("Aim delay"); SliderFloatC("##adel", &cfg_a_delay_ms, 0.f, 400.f, "%.0f", sw_);
            ImGui::TextUnformatted("TB delay");  SliderFloatC("##tbdel", &cfg_tb_delay_ms, 0.f, 200.f, "%.0f", sw_);
            ImGui::TextUnformatted("TB jitter"); SliderFloatC("##tbjit", &cfg_tb_jitter_ms, 0.f, 60.f, "%.0f", sw_);
            break;
        case 1:
            ImGui::TextUnformatted("Box thickness"); SliderFloatC("##bth", &cfg_box_thick, 0.8f, 4.f, "%.1f", sw_);
            break;
        case 2:
            ImGui::TextUnformatted("World dist"); SliderFloatC("##wdist", &cfg_w_dist, 50.f, 2000.f, "%.0f", sw_);
            break;
        case 3:
            ImGui::TextUnformatted("Triggerbot key"); ImGui::Text("  -> %s", keyName(cfg_tb_key));
            if (ImGui::Button("Rebind TB")) { cfg_waitkey = 4; g_waitRelease = true; }
            ImGui::TextUnformatted("Aimbot key"); ImGui::Text("  -> %s", keyName(cfg_aim_key));
            if (ImGui::Button("Rebind Aim")) { cfg_waitkey = 5; g_waitRelease = true; }
            ImGui::TextUnformatted("Menu key"); ImGui::Text("  -> %s", keyName(cfg_menu_key));
            if (ImGui::Button("Rebind Menu")) { cfg_waitkey = 1; g_waitRelease = true; }
            if (cfg_waitkey) ImGui::TextColored(ImVec4(0.659f,0.333f,0.969f,1.f), "Press a key...");
            break;
        case 4: {
            float bw2 = (sw_ - 8.f) * 0.5f;
            if (bw2 < 30.f) bw2 = 30.f;
            if (ImGui::Button("Find All Offsets", ImVec2(bw2, 30))) findOffsets();
            ImGui::SameLine();
            if (ImGui::Button("Copy", ImVec2(bw2, 30))) copyLogToClipboard();

            float logH = childH - 42.f; if (logH < 30.f) logH = 30.f;
            ImGui::BeginChild("##log", ImVec2(0, logH), false,
                              ImGuiWindowFlags_NoScrollbar | ImGuiWindowFlags_NoBackground);
            for (auto& l : g_log) ImGui::TextUnformatted(l.c_str());
            ImGui::Dummy(ImVec2(0, 1));
            ImGui::EndChild();
            break;
        }
    }
    ImGui::Dummy(ImVec2(1, 1));
    ImGui::EndChild();

    dl->AddRectFilled(ImVec2(x,botY), ImVec2(x+w,botY+botH), IM_COL32(20,20,22,255), 16.f);
    dl->AddRect(ImVec2(x,botY), ImVec2(x+w,botY+botH), IM_COL32(34,34,37,255), 16.f);
    dl->AddText(ImVec2(x+16, botY+14), IM_COL32(130,138,152,255), "Target Bone");
    float bw = (w-28-16)/3.f, bh = 46.f, by = botY+46;
    if (bw < 20.f) bw = 20.f;
    if (bh > botH - 46.f) bh = botH - 46.f;
    if (bh < 20.f) bh = 20.f;
    const char* names[3] = { "Head", "Chest", "Feet" };
    for (int i = 0; i < 3; ++i) {
        ImGui::PushID(i+50);
        ImVec2 p(x+14+i*(bw+8), by);
        ImGui::SetCursorScreenPos(p);
        if (ImGui::InvisibleButton("##bone", ImVec2(bw,bh), ImGuiButtonFlags_MouseButtonLeft)) config_bone = i;
        dl->AddRectFilled(p, ImVec2(p.x+bw, p.y+bh), IM_COL32(26,26,29,255), 12.f);
        if (config_bone == i) dl->AddRect(p, ImVec2(p.x+bw,p.y+bh), IM_COL32(120,72,200,255), 12.f);
        dl->AddText(ImVec2(p.x+bw*0.5f-ImGui::CalcTextSize(names[i]).x*0.5f, p.y+bh*0.5f-7.f),
                    config_bone==i?IM_COL32(255,255,255,255):IM_COL32(120,122,130,255), names[i]);
        ImGui::PopID();
    }

    ImGui::SetCursorScreenPos(ImVec2(x, y));
    ImGui::Dummy(ImVec2(w, h));
}

// ============================ MENU ==========================================
static void drawMenu() {
    const float W = 1000.f, H = 640.f;
    ImGui::SetNextWindowSize(ImVec2(W, H), ImGuiCond_Always);
    ImGui::SetNextWindowPos(ImVec2((g_sw-W)*0.5f, (g_sh-H)*0.5f), ImGuiCond_FirstUseEver);
    ImGui::Begin("##wraith", &cfg_open,
        ImGuiWindowFlags_NoTitleBar | ImGuiWindowFlags_NoResize | ImGuiWindowFlags_NoScrollbar
        | ImGuiWindowFlags_NoMove);

    ImVec2 wp = ImGui::GetWindowPos();
    ImDrawList* dl = ImGui::GetWindowDrawList();
    float dt = ImGui::GetIO().DeltaTime;

    float alpha = animLerp(ImGui::GetID("##menuopen"), 1.f, 14.f, dt);

    dl->AddRectFilled(ImVec2(wp.x, wp.y), ImVec2(wp.x+W, wp.y+H), colA(IM_COL32(14,14,16,255), alpha), 24.f);
    dl->AddRect(ImVec2(wp.x, wp.y), ImVec2(wp.x+W, wp.y+H), colA(IM_COL32(34,34,37,255), alpha), 24.f, 0, 1.f);

    float pad = 16.f;
    float sideW = 210.f;
    float rightW = 280.f;
    float centerW = W - sideW - rightW - pad*4;
    Sidebar(wp.x+pad, wp.y+pad, sideW, H-pad*2, alpha);
    Center (wp.x+pad*2+sideW, wp.y+pad*2, centerW, H-pad*3);
    Right  (wp.x+pad*3+sideW+centerW, wp.y+pad*2, rightW, H-pad*3);

    ImGui::SetCursorScreenPos(wp);
    ImGui::Dummy(ImVec2(W, H + 64.f));

    ImGui::End();
}

// ============================ WINDOW PROC ===================================
static LRESULT CALLBACK WndProc(HWND hWnd, UINT msg, WPARAM wp, LPARAM lp) {
    if (ImGui::GetCurrentContext() && ImGui_ImplWin32_WndProcHandler(hWnd, msg, wp, lp)) return true;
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

    DWM_BLURBEHIND bb{};
    bb.dwFlags = DWM_BB_ENABLE;
    bb.fEnable = TRUE;
    DwmEnableBlurBehindWindow(hwnd, &bb);

    ID3D11Device* dev = nullptr; ID3D11DeviceContext* ctx = nullptr;
    IDXGISwapChain* sc = nullptr;
    DXGI_SWAP_CHAIN_DESC sd{};
    sd.BufferCount = 1;
    sd.BufferDesc.Width = sw; sd.BufferDesc.Height = sh;
    sd.BufferDesc.Format = DXGI_FORMAT_R8G8B8A8_UNORM;
    sd.BufferUsage = DXGI_USAGE_RENDER_TARGET_OUTPUT;
    sd.OutputWindow = hwnd;
    sd.SampleDesc.Count = 1;
    sd.Windowed = TRUE;
    sd.SwapEffect = DXGI_SWAP_EFFECT_DISCARD;
    if (FAILED(D3D11CreateDeviceAndSwapChain(nullptr, D3D_DRIVER_TYPE_HARDWARE, nullptr, 0,
        nullptr, 0, D3D11_SDK_VERSION, &sd, &sc, &dev, nullptr, &ctx))) return 1;

    ID3D11RenderTargetView* rtv = nullptr;
    {
        ID3D11Texture2D* bb2 = nullptr;
        sc->GetBuffer(0, __uuidof(ID3D11Texture2D), (void**)&bb2);
        if (bb2) { dev->CreateRenderTargetView(bb2, nullptr, &rtv); bb2->Release(); }
    }

    IMGUI_CHECKVERSION();
    ImGui::CreateContext();
    ImGuiIO& io = ImGui::GetIO();
    io.ConfigFlags |= ImGuiConfigFlags_NavEnableKeyboard;
    ApplyWraithTheme();
    ImGui_ImplWin32_Init(hwnd);
    ImGui_ImplDX11_Init(dev, ctx);
    makeGengarTexture(dev);

    if (ensureProc()) g_gameHwnd = findGameWindow();
    logLine("[INIT] Robrun Wraith  --  INSERT toggles menu, END quits");

    static bool prevMenuDown = false;
    static bool prevOpen = false;
    MSG msg{};
    while (msg.message != WM_QUIT) {
        if (PeekMessage(&msg, nullptr, 0, 0, PM_REMOVE)) {
            TranslateMessage(&msg); DispatchMessage(&msg); continue;
        }
        ImGui_ImplDX11_NewFrame();
        ImGui_ImplWin32_NewFrame();
        ImGui::NewFrame();

        bool menuDown = (GetAsyncKeyState(cfg_menu_key) & 0x8000) != 0;
        if (menuDown && !prevMenuDown) {
            cfg_open = !cfg_open;
            if (!cfg_open) { cfg_waitkey = 0; g_waitRelease = false; }
        }
        prevMenuDown = menuDown;

        if (GetAsyncKeyState(VK_END) & 0x8000) PostQuitMessage(0);

        if (cfg_open != prevOpen) {
            LONG_PTR ex = GetWindowLongPtrW(g_overlayHwnd, GWL_EXSTYLE);
            if (cfg_open) ex &= ~(LONG_PTR)(WS_EX_TRANSPARENT | WS_EX_NOACTIVATE);
            else          ex |=  (LONG_PTR)(WS_EX_TRANSPARENT | WS_EX_NOACTIVATE);
            SetWindowLongPtrW(g_overlayHwnd, GWL_EXSTYLE, ex);
            prevOpen = cfg_open;
        }

        updateKeyCapture();

        bool pAlive = ensureProc();
        if (pAlive) { updateBounds(); updateTopmost(); }

        ImDrawList* dl = ImGui::GetBackgroundDrawList();
        if (pAlive) {
            drawPlayerEsp(dl, g_sw, g_sh);
            drawWorldEsp(dl, g_sw, g_sh);
            drawFov(dl, g_sw, g_sh);
            doTriggerbot();
            doSmoothAimbot();
        } else {
            invalidatePlayerBox();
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
    if (g_gengarTex) { g_gengarTex->Release(); g_gengarTex = nullptr; }
    P.detach();
    return 0;
}
