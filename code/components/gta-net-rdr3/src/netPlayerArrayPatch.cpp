#include <StdInc.h>

#include <Hooking.h>
#include <Hooking.Stubs.h>
#include <MinHook.h>
#include <NetLibrary.h>

#include <GameInit.h>
#include <DirectXMath.h>

#include <CoreNetworking.h>
#include <CrossBuildRuntime.h>
#include <Error.h>
#include <CloneManager.h>
#include <xmmintrin.h>
#include <netPlayerManager.h>
#include <netObjectMgr.h>
#include <netObject.h>
#include <CoreConsole.h>

/*
* Patch out inlined instances of playerLists that are intentionally capped at 32 players
* This patch also provides backwards-compatability for non-onesync ensuring behaviour remains the same
*/

extern ICoreGameInit* icgi;

extern CNetGamePlayer* g_players[256];
extern CNetGamePlayer* g_playerListRemote[256];
extern int g_playerListCountRemote;

static CNetGamePlayer** GetPlayers()
{
	if (icgi->OneSyncEnabled)
	{
		return g_players;
	}

	//@TODO: non-onesync support
	return nullptr;
}

static CNetGamePlayer** GetPlayersRemote()
{
	if (icgi->OneSyncEnabled)
	{
		return g_playerListRemote;
	}

	//@TODO: non-onesync support
	return nullptr;
}

static CNetGamePlayer* GetPlayerByIndex(uint8_t index)
{
	if (!icgi->OneSyncEnabled)
	{
		//@TODO: non-onesync support
		return nullptr;
	}

	if (index < 0 || index >= 256)
	{
		return nullptr;
	}

	return g_players[index];
}

static int GetPlayerCount()
{
	if (icgi->OneSyncEnabled)
	{
		return g_playerListCountRemote;
	}

	//@TODO: non-onesync support
	return 0;
}

static constexpr char kVehicleSceneHookLabel[] = "rdr3.vehicle-scene-player-lookup";
static constexpr size_t kVehicleSceneOverwriteSize = 12;
static constexpr uint8_t kVehicleSceneOverwrittenBytes[kVehicleSceneOverwriteSize] = {
	0x40, 0x0F, 0xB6, 0xC6,                         // movzx eax, sil
	0x48, 0x8B, 0xB4, 0xC5, 0x80, 0x01, 0x00, 0x00  // mov rsi, [rbp+rax*8+0x180]
};
static constexpr uint8_t kVehicleSceneContinuationBytes[] = {
	0x8B, 0x8F, 0x90, 0x0B, 0x00, 0x00 // mov ecx, [rdi+0xb90]
};

struct VehicleSceneHookPreflight
{
	const char* refusalReason = nullptr;
	uintptr_t targetRva = std::numeric_limits<uintptr_t>::max();
	uint8_t originalBytes[kVehicleSceneOverwriteSize]{};
};

static bool IsExecutableMemoryProtection(DWORD protection)
{
	switch (protection & 0xFF)
	{
		case PAGE_EXECUTE:
		case PAGE_EXECUTE_READ:
		case PAGE_EXECUTE_READWRITE:
		case PAGE_EXECUTE_WRITECOPY:
			return true;
	}

	return false;
}

static bool ValidateExecutableRange(const void* address, size_t size, uintptr_t* allocationBase)
{
	if (!address || size == 0)
	{
		return false;
	}

	const uintptr_t start = reinterpret_cast<uintptr_t>(address);
	if (size > std::numeric_limits<uintptr_t>::max() - start)
	{
		return false;
	}

	const uintptr_t end = start + size;
	uintptr_t cursor = start;
	uintptr_t expectedAllocationBase = 0;
	while (cursor < end)
	{
		MEMORY_BASIC_INFORMATION memoryInfo{};
		if (VirtualQuery(reinterpret_cast<const void*>(cursor), &memoryInfo, sizeof(memoryInfo)) != sizeof(memoryInfo) ||
			memoryInfo.State != MEM_COMMIT ||
			(memoryInfo.Protect & (PAGE_GUARD | PAGE_NOACCESS)) ||
			!IsExecutableMemoryProtection(memoryInfo.Protect))
		{
			return false;
		}

		const uintptr_t regionBase = reinterpret_cast<uintptr_t>(memoryInfo.BaseAddress);
		const uintptr_t regionAllocationBase = reinterpret_cast<uintptr_t>(memoryInfo.AllocationBase);
		if (cursor < regionBase || memoryInfo.RegionSize > std::numeric_limits<uintptr_t>::max() - regionBase)
		{
			return false;
		}

		const uintptr_t regionEnd = regionBase + memoryInfo.RegionSize;
		if (regionEnd <= cursor || (expectedAllocationBase && expectedAllocationBase != regionAllocationBase))
		{
			return false;
		}

		expectedAllocationBase = regionAllocationBase;
		cursor = (std::min)(end, regionEnd);
	}

	if (allocationBase)
	{
		*allocationBase = expectedAllocationBase;
	}

	return true;
}

static VehicleSceneHookPreflight ValidateVehicleSceneHookBytes(const uint8_t* bytes, size_t size)
{
	VehicleSceneHookPreflight preflight;
	if (!bytes || size < kVehicleSceneOverwriteSize)
	{
		preflight.refusalReason = "incomplete 12-byte overwritten instruction sequence";
	}
	else if (memcmp(bytes, kVehicleSceneOverwrittenBytes, 4) != 0)
	{
		preflight.refusalReason = "expected movzx eax, sil instruction is missing";
	}
	else if (memcmp(bytes + 4, kVehicleSceneOverwrittenBytes + 4, 4) != 0)
	{
		preflight.refusalReason = "expected rbp/rax indexed player load instruction is missing";
	}
	else if (memcmp(bytes + 8, kVehicleSceneOverwrittenBytes + 8, 4) != 0)
	{
		preflight.refusalReason = "player-array displacement is not the expected 0x180";
	}
	else
	{
		memcpy(preflight.originalBytes, bytes, kVehicleSceneOverwriteSize);
	}

	return preflight;
}

static bool BeginVehicleSceneHookApplication(const VehicleSceneHookPreflight& preflight, bool* applicationEntered)
{
	if (preflight.refusalReason)
	{
		return false;
	}

	if (applicationEntered)
	{
		*applicationEntered = true;
	}

	return true;
}

static void RefuseVehicleSceneHook(const VehicleSceneHookPreflight& preflight)
{
	if (preflight.targetRva != std::numeric_limits<uintptr_t>::max())
	{
		trace("Vehicle-scene hook preflight: label=%s targetRva=0x%llx result=%s\n",
			kVehicleSceneHookLabel, static_cast<unsigned long long>(preflight.targetRva), preflight.refusalReason);
		FatalError("Vehicle-scene hook preflight refused for %s at module RVA 0x%llx: %s",
			kVehicleSceneHookLabel, static_cast<unsigned long long>(preflight.targetRva), preflight.refusalReason);
	}
	else
	{
		trace("Vehicle-scene hook preflight: label=%s targetRva=unavailable result=%s\n",
			kVehicleSceneHookLabel, preflight.refusalReason);
		FatalError("Vehicle-scene hook preflight refused for %s at module RVA unavailable: %s",
			kVehicleSceneHookLabel, preflight.refusalReason);
	}
}

struct VehicleScenePlayerLookupStub : jitasm::Frontend
{
	uintptr_t lookupAddress = 0;
	uintptr_t continuationAddress = 0;

	void Init(uintptr_t lookup, uintptr_t continuation)
	{
		lookupAddress = lookup;
		continuationAddress = continuation;
	}

	virtual void InternalMain() override
	{
		// The overwritten instructions preserve RFLAGS and RCX.
		pushfq();
		push(rcx);

		// Exact first overwritten instruction; EAX zero-extension defines RAX.
		// This jitasm version cannot safely name SIL. Copying RSI and masking EAX
		// produces the same zero-extended low byte, and popfq restores the
		// original instruction's unchanged flags.
		mov(rax, rsi);
		and(eax, 0xFF);
		push(rax);

		// Entry RSP is 16-byte aligned. Three pushes require 0x28 bytes for
		// 32-byte home space and call-site alignment.
		sub(rsp, 0x28);
		mov(ecx, eax);
		mov(r11, lookupAddress);
		call(r11);
		add(rsp, 0x28);

		mov(rsi, rax); // Intentional replacement for the indexed array load.
		pop(rax);
		pop(rcx);
		popfq();

		mov(r11, continuationAddress);
		jmp(r11);
	}
};

#ifdef _DEBUG
struct VehicleSceneFixturePlayerTable
{
	uint64_t guardBefore;
	CNetGamePlayer* entries[256];
	uint64_t guardAfter;
};

struct alignas(16) VehicleSceneBaselineFrame
{
	uint64_t guardBefore[2];
	uint8_t rbpBase[0x180];
	CNetGamePlayer* entries[32];
	uint64_t guardAfter[2];
};

static_assert(
	offsetof(VehicleSceneBaselineFrame, entries) - offsetof(VehicleSceneBaselineFrame, rbpBase) == 0x180,
	"vehicle-scene baseline entries must begin at RBP+0x180");
static_assert(sizeof(CNetGamePlayer*) == 8, "vehicle-scene baseline requires an 8-byte pointer scale");

struct VehicleSceneFixtureResult
{
	uintptr_t expectedRsp;
	uintptr_t observedRsp;
	uintptr_t helperRsp;
	uint64_t expectedFlags;
	uint64_t observedFlags;
	uint64_t observedRax;
	uint64_t observedRcx;
	uint64_t observedRsi;
	uint64_t observedRbx;
	uint64_t observedRbp;
	uint64_t observedRdi;
	uint64_t observedR12;
	uint64_t observedR13;
	uint64_t observedR14;
	uint64_t observedR15;
	uint64_t stackGuardLow;
	uint64_t stackGuardHigh;
	uint8_t observedXmm7[16];
	uint8_t observedXmm8[16];
	uint8_t helperIndex;
	bool helperCalled;
	bool helperRspAligned;
	bool shadowSpaceValid;
};

static constexpr uint64_t kVehicleSceneFixtureGuardBefore = 0x3141592653589793;
static constexpr uint64_t kVehicleSceneFixtureGuardAfter = 0x2718281828459045;
static constexpr uint64_t kVehicleSceneFixtureStackGuardLow = 0xBADC0FFEE0DDF00D;
static constexpr uint64_t kVehicleSceneFixtureStackGuardHigh = 0xC001D00DDEADC0DE;
static constexpr uint64_t kVehicleSceneFixtureRcx = 0x1020304050607080;
static constexpr uint64_t kVehicleSceneFixtureRbx = 0x1122334455667788;
static constexpr uint64_t kVehicleSceneFixtureRbp = 0x8877665544332211;
static constexpr uint64_t kVehicleSceneFixtureRdi = 0xA1A2A3A4A5A6A7A8;
static constexpr uint64_t kVehicleSceneFixtureR12 = 0x1212121212121212;
static constexpr uint64_t kVehicleSceneFixtureR13 = 0x1313131313131313;
static constexpr uint64_t kVehicleSceneFixtureR14 = 0x1414141414141414;
static constexpr uint64_t kVehicleSceneFixtureR15 = 0x1515151515151515;
static constexpr uint64_t kVehicleSceneFixtureFlagMask = 0xCD5; // OF, DF, SF, ZF, AF, PF, CF
static constexpr uint64_t kVehicleSceneBaselineGuardBefore[] = {
	0x0123456789ABCDEF, 0xFEDCBA9876543210
};
static constexpr uint64_t kVehicleSceneBaselineGuardAfter[] = {
	0x0F1E2D3C4B5A6978, 0x8877665544332211
};

alignas(16) static const uint8_t kVehicleSceneFixtureXmm7[16] = {
	0x07, 0x17, 0x27, 0x37, 0x47, 0x57, 0x67, 0x77,
	0x87, 0x97, 0xA7, 0xB7, 0xC7, 0xD7, 0xE7, 0xF7
};
alignas(16) static const uint8_t kVehicleSceneFixtureXmm8[16] = {
	0x08, 0x18, 0x28, 0x38, 0x48, 0x58, 0x68, 0x78,
	0x88, 0x98, 0xA8, 0xB8, 0xC8, 0xD8, 0xE8, 0xF8
};

static VehicleSceneFixturePlayerTable g_vehicleSceneFixturePlayers;
static VehicleSceneFixtureResult g_vehicleSceneFixtureResult;
static uint8_t g_vehicleSceneFixturePlayerStorage[256];
static VehicleSceneBaselineFrame g_vehicleSceneBaselineFrame;

static CNetGamePlayer* VehicleSceneFixtureLookup(uint8_t index)
{
	auto& result = g_vehicleSceneFixtureResult;
	result.helperCalled = true;
	result.helperIndex = index;

	const uintptr_t returnAddressSlot = reinterpret_cast<uintptr_t>(_AddressOfReturnAddress());
	result.helperRsp = returnAddressSlot;
	result.helperRspAligned = (returnAddressSlot & 0xF) == 8;

	auto shadowSpace = reinterpret_cast<volatile uint64_t*>(returnAddressSlot + sizeof(uintptr_t));
	static constexpr uint64_t kShadowCanaries[] = {
		0x5151515151515151, 0x6262626262626262,
		0x7373737373737373, 0x8484848484848484
	};
	for (size_t slot = 0; slot < std::size(kShadowCanaries); ++slot)
	{
		shadowSpace[slot] = kShadowCanaries[slot];
	}

	result.shadowSpaceValid = true;
	for (size_t slot = 0; slot < std::size(kShadowCanaries); ++slot)
	{
		result.shadowSpaceValid = result.shadowSpaceValid && shadowSpace[slot] == kShadowCanaries[slot];
	}

	return g_vehicleSceneFixturePlayers.entries[g_vehicleSceneFixtureResult.helperIndex];
}

using VehicleSceneBaselineReference = CNetGamePlayer*(*)(const void*, uint64_t, uintptr_t*);

static void* CreateVehicleSceneBaselineReference()
{
	// Win64 wrapper:
	//   save RBP/RSI; RBP = controlled frame base; RSI = controlled input
	//   execute the exact overwritten bytes
	//   record the effective address independently; return the loaded pointer
	static constexpr uint8_t kReferenceCode[] = {
		0x55,                                                       // push rbp
		0x56,                                                       // push rsi
		0x48, 0x8B, 0xE9,                                         // mov rbp, rcx
		0x48, 0x8B, 0xF2,                                         // mov rsi, rdx
		0x40, 0x0F, 0xB6, 0xC6,                                   // movzx eax, sil
		0x48, 0x8B, 0xB4, 0xC5, 0x80, 0x01, 0x00, 0x00,           // mov rsi, [rbp+rax*8+0x180]
		0x48, 0x8D, 0x8C, 0xC5, 0x80, 0x01, 0x00, 0x00,           // lea rcx, [rbp+rax*8+0x180]
		0x49, 0x89, 0x08,                                         // mov [r8], rcx
		0x48, 0x8B, 0xC6,                                         // mov rax, rsi
		0x5E,                                                       // pop rsi
		0x5D,                                                       // pop rbp
		0xC3                                                        // ret
	};
	static constexpr size_t kOriginalInstructionOffset = 8;
	static_assert(kOriginalInstructionOffset + kVehicleSceneOverwriteSize <= sizeof(kReferenceCode));

	if (memcmp(kReferenceCode + kOriginalInstructionOffset,
			kVehicleSceneOverwrittenBytes,
			kVehicleSceneOverwriteSize) != 0)
	{
		FatalError("Vehicle-scene baseline fixture failed for %s "
			"(reference does not contain the exact original instruction bytes)",
			kVehicleSceneHookLabel);
		return nullptr;
	}

	void* code = VirtualAlloc(nullptr, sizeof(kReferenceCode), MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);
	if (!code)
	{
		FatalError("Vehicle-scene baseline fixture failed for %s "
			"(could not allocate executable reference storage)",
			kVehicleSceneHookLabel);
		return nullptr;
	}

	memcpy(code, kReferenceCode, sizeof(kReferenceCode));
	DWORD oldProtection = 0;
	if (!VirtualProtect(code, sizeof(kReferenceCode), PAGE_EXECUTE_READ, &oldProtection))
	{
		VirtualFree(code, 0, MEM_RELEASE);
		FatalError("Vehicle-scene baseline fixture failed for %s "
			"(could not protect executable reference storage)",
			kVehicleSceneHookLabel);
		return nullptr;
	}

	if (!FlushInstructionCache(GetCurrentProcess(), code, sizeof(kReferenceCode)))
	{
		VirtualFree(code, 0, MEM_RELEASE);
		FatalError("Vehicle-scene baseline fixture failed for %s "
			"(could not flush executable reference storage)",
			kVehicleSceneHookLabel);
		return nullptr;
	}

	return code;
}

struct VehicleSceneFixtureContinuation : jitasm::Frontend
{
	virtual void InternalMain() override
	{
		pushfq();
		pop(rdx);
		mov(r10, reinterpret_cast<uintptr_t>(&g_vehicleSceneFixtureResult));
		mov(qword_ptr[r10 + offsetof(VehicleSceneFixtureResult, observedFlags)], rdx);
		mov(qword_ptr[r10 + offsetof(VehicleSceneFixtureResult, observedRsp)], rsp);
		mov(qword_ptr[r10 + offsetof(VehicleSceneFixtureResult, observedRax)], rax);
		mov(qword_ptr[r10 + offsetof(VehicleSceneFixtureResult, observedRcx)], rcx);
		mov(qword_ptr[r10 + offsetof(VehicleSceneFixtureResult, observedRsi)], rsi);
		mov(qword_ptr[r10 + offsetof(VehicleSceneFixtureResult, observedRbx)], rbx);
		mov(qword_ptr[r10 + offsetof(VehicleSceneFixtureResult, observedRbp)], rbp);
		mov(qword_ptr[r10 + offsetof(VehicleSceneFixtureResult, observedRdi)], rdi);
		mov(qword_ptr[r10 + offsetof(VehicleSceneFixtureResult, observedR12)], r12);
		mov(qword_ptr[r10 + offsetof(VehicleSceneFixtureResult, observedR13)], r13);
		mov(qword_ptr[r10 + offsetof(VehicleSceneFixtureResult, observedR14)], r14);
		mov(qword_ptr[r10 + offsetof(VehicleSceneFixtureResult, observedR15)], r15);
		mov(rdx, qword_ptr[rsp]);
		mov(qword_ptr[r10 + offsetof(VehicleSceneFixtureResult, stackGuardLow)], rdx);
		mov(rdx, qword_ptr[rsp + 0x20]);
		mov(qword_ptr[r10 + offsetof(VehicleSceneFixtureResult, stackGuardHigh)], rdx);
		movdqu(xmmword_ptr[r10 + offsetof(VehicleSceneFixtureResult, observedXmm7)], xmm7);
		movdqu(xmmword_ptr[r10 + offsetof(VehicleSceneFixtureResult, observedXmm8)], xmm8);

		add(rsp, 0x28);
		pop(r15);
		pop(r14);
		pop(r13);
		pop(r12);
		pop(rdi);
		pop(rsi);
		pop(rbp);
		pop(rbx);
		ret();
	}
};

struct VehicleSceneFixtureEntry : jitasm::Frontend
{
	uintptr_t targetAddress = 0;

	void Init(uintptr_t target)
	{
		targetAddress = target;
	}

	virtual void InternalMain() override
	{
		push(rbx);
		push(rbp);
		push(rsi);
		push(rdi);
		push(r12);
		push(r13);
		push(r14);
		push(r15);

		// Caller-owned stack guards also reproduce the hook's aligned entry RSP.
		sub(rsp, 0x28);
		mov(r10, kVehicleSceneFixtureStackGuardLow);
		mov(qword_ptr[rsp], r10);
		mov(r10, kVehicleSceneFixtureStackGuardHigh);
		mov(qword_ptr[rsp + 0x20], r10);

		mov(rsi, 0x5A5A5A5A5A5A5A00);
		and(rcx, 0xFF);
		or(rsi, rcx);
		mov(rcx, kVehicleSceneFixtureRcx);
		mov(rbx, kVehicleSceneFixtureRbx);
		mov(rbp, kVehicleSceneFixtureRbp);
		mov(rdi, kVehicleSceneFixtureRdi);
		mov(r12, kVehicleSceneFixtureR12);
		mov(r13, kVehicleSceneFixtureR13);
		mov(r14, kVehicleSceneFixtureR14);
		mov(r15, kVehicleSceneFixtureR15);
		mov(r10, reinterpret_cast<uintptr_t>(kVehicleSceneFixtureXmm7));
		movdqu(xmm7, xmmword_ptr[r10]);
		mov(r10, reinterpret_cast<uintptr_t>(kVehicleSceneFixtureXmm8));
		movdqu(xmm8, xmmword_ptr[r10]);

		// Set flags only after all flag-changing fixture setup.
		cld();
		mov(eax, 0);
		cmp(eax, 1);
		pushfq();
		pop(rdx);
		mov(r10, reinterpret_cast<uintptr_t>(&g_vehicleSceneFixtureResult));
		mov(qword_ptr[r10 + offsetof(VehicleSceneFixtureResult, expectedFlags)], rdx);
		mov(qword_ptr[r10 + offsetof(VehicleSceneFixtureResult, expectedRsp)], rsp);

		mov(r11, targetAddress);
		jmp(r11);
	}
};

static void RunVehicleSceneHookNegativeFixture()
{
	uint8_t fixture[kVehicleSceneOverwriteSize];
	memcpy(fixture, kVehicleSceneOverwrittenBytes, sizeof(fixture));
	fixture[8] ^= 0x08;
	uint8_t before[kVehicleSceneOverwriteSize];
	memcpy(before, fixture, sizeof(before));

	auto preflight = ValidateVehicleSceneHookBytes(fixture, sizeof(fixture));
	bool applicationEntered = false;
	const bool accepted = BeginVehicleSceneHookApplication(preflight, &applicationEntered);
	const bool unchanged = memcmp(fixture, before, sizeof(fixture)) == 0;
	const bool expectedReason = preflight.refusalReason &&
		strcmp(preflight.refusalReason, "player-array displacement is not the expected 0x180") == 0;

	trace("Vehicle-scene hook negative fixture: label=%s result=%s unchanged=%s applicationEntered=%s\n",
		kVehicleSceneHookLabel,
		preflight.refusalReason ? preflight.refusalReason : "unexpectedly validated",
		unchanged ? "true" : "false",
		applicationEntered ? "true" : "false");
	if (accepted || applicationEntered || !unchanged || !expectedReason)
	{
		FatalError("Vehicle-scene hook negative fixture failed for %s "
			"(reason=%s unchanged=%s applicationEntered=%s)",
			kVehicleSceneHookLabel,
			preflight.refusalReason ? preflight.refusalReason : "unexpectedly validated",
			unchanged ? "true" : "false",
			applicationEntered ? "true" : "false");
	}
}

static void RunVehicleSceneHookExecutableFixture()
{
	g_vehicleSceneFixturePlayers.guardBefore = kVehicleSceneFixtureGuardBefore;
	g_vehicleSceneFixturePlayers.guardAfter = kVehicleSceneFixtureGuardAfter;
	for (size_t index = 0; index < std::size(g_vehicleSceneFixturePlayers.entries); ++index)
	{
		g_vehicleSceneFixturePlayers.entries[index] =
			reinterpret_cast<CNetGamePlayer*>(&g_vehicleSceneFixturePlayerStorage[index]);
	}

	memset(&g_vehicleSceneBaselineFrame, 0xA5, sizeof(g_vehicleSceneBaselineFrame));
	memcpy(g_vehicleSceneBaselineFrame.guardBefore,
		kVehicleSceneBaselineGuardBefore,
		sizeof(kVehicleSceneBaselineGuardBefore));
	memcpy(g_vehicleSceneBaselineFrame.guardAfter,
		kVehicleSceneBaselineGuardAfter,
		sizeof(kVehicleSceneBaselineGuardAfter));
	// Populate the independent original-layout table separately from the
	// replacement helper table, deliberately using matching pointer values.
	for (size_t index = 0; index < std::size(g_vehicleSceneBaselineFrame.entries); ++index)
	{
		g_vehicleSceneBaselineFrame.entries[index] =
			reinterpret_cast<CNetGamePlayer*>(&g_vehicleSceneFixturePlayerStorage[index]);
	}

	void* baselineCode = CreateVehicleSceneBaselineReference();
	if (!baselineCode)
	{
		return;
	}
	auto invokeBaseline = reinterpret_cast<VehicleSceneBaselineReference>(baselineCode);

	static VehicleSceneFixtureContinuation continuation;
	static VehicleScenePlayerLookupStub lookupStub;
	lookupStub.Init(reinterpret_cast<uintptr_t>(&VehicleSceneFixtureLookup),
		reinterpret_cast<uintptr_t>(continuation.GetCode()));
	static void* relay = hook::AllocateFunctionStub(lookupStub.GetCode(), 0);
	static VehicleSceneFixtureEntry entry;
	entry.Init(reinterpret_cast<uintptr_t>(relay));
	auto invoke = reinterpret_cast<void(*)(uint8_t)>(entry.GetCode());

	static constexpr uint8_t kFixtureIndices[] = { 0, 31, 32, 127, 128 };
	for (uint8_t index : kFixtureIndices)
	{
		const bool baselineApplicable = index < 32;
		VehicleSceneBaselineFrame baselineBefore{};
		uintptr_t observedBaselineAddress = 0;
		CNetGamePlayer* baselinePlayer = nullptr;
		if (baselineApplicable)
		{
			memcpy(&baselineBefore, &g_vehicleSceneBaselineFrame, sizeof(baselineBefore));
			const uint64_t baselineRsi = 0x5A5A5A5A5A5A5A00 | index;
			baselinePlayer = invokeBaseline(
				g_vehicleSceneBaselineFrame.rbpBase,
				baselineRsi,
				&observedBaselineAddress);
		}

		memset(&g_vehicleSceneFixtureResult, 0, sizeof(g_vehicleSceneFixtureResult));
		invoke(index);

		const auto& result = g_vehicleSceneFixtureResult;
		const uintptr_t expectedPlayer = reinterpret_cast<uintptr_t>(g_vehicleSceneFixturePlayers.entries[index]);
		const bool flagsPreserved =
			((result.expectedFlags ^ result.observedFlags) & kVehicleSceneFixtureFlagMask) == 0;
		const uintptr_t expectedBaselineAddress =
			reinterpret_cast<uintptr_t>(g_vehicleSceneBaselineFrame.rbpBase) +
			0x180 + (static_cast<uintptr_t>(index) * sizeof(CNetGamePlayer*));
		const bool baselineAddressExact = !baselineApplicable ||
			(observedBaselineAddress == expectedBaselineAddress &&
			 expectedBaselineAddress ==
				reinterpret_cast<uintptr_t>(&g_vehicleSceneBaselineFrame.entries[index]));
		const bool baselineUnderflowIntact = !baselineApplicable ||
			memcmp(g_vehicleSceneBaselineFrame.guardBefore,
				baselineBefore.guardBefore,
				sizeof(g_vehicleSceneBaselineFrame.guardBefore)) == 0;
		const bool baselineOverflowIntact = !baselineApplicable ||
			memcmp(g_vehicleSceneBaselineFrame.guardAfter,
				baselineBefore.guardAfter,
				sizeof(g_vehicleSceneBaselineFrame.guardAfter)) == 0;
		const bool baselinePrefixIntact = !baselineApplicable ||
			memcmp(g_vehicleSceneBaselineFrame.rbpBase,
				baselineBefore.rbpBase,
				sizeof(g_vehicleSceneBaselineFrame.rbpBase)) == 0;
		const bool baselineEntriesIntact = !baselineApplicable ||
			memcmp(g_vehicleSceneBaselineFrame.entries,
				baselineBefore.entries,
				sizeof(g_vehicleSceneBaselineFrame.entries)) == 0;
		const bool baselineEquivalent = !baselineApplicable ||
			(reinterpret_cast<uintptr_t>(baselinePlayer) == result.observedRsi &&
			 reinterpret_cast<uintptr_t>(baselinePlayer) ==
				reinterpret_cast<uintptr_t>(g_vehicleSceneBaselineFrame.entries[index]));
		const bool baselinePassed =
			baselineAddressExact && baselineUnderflowIntact && baselineOverflowIntact &&
			baselinePrefixIntact && baselineEntriesIntact && baselineEquivalent;
		const bool passed =
			result.helperCalled && result.helperIndex == index &&
			result.observedRsi == expectedPlayer && result.observedRax == index &&
			result.observedRcx == kVehicleSceneFixtureRcx &&
			result.observedRsp == result.expectedRsp &&
			result.helperRspAligned && result.shadowSpaceValid &&
			result.observedRbx == kVehicleSceneFixtureRbx &&
			result.observedRbp == kVehicleSceneFixtureRbp &&
			result.observedRdi == kVehicleSceneFixtureRdi &&
			result.observedR12 == kVehicleSceneFixtureR12 &&
			result.observedR13 == kVehicleSceneFixtureR13 &&
			result.observedR14 == kVehicleSceneFixtureR14 &&
			result.observedR15 == kVehicleSceneFixtureR15 &&
			result.stackGuardLow == kVehicleSceneFixtureStackGuardLow &&
			result.stackGuardHigh == kVehicleSceneFixtureStackGuardHigh &&
			memcmp(result.observedXmm7, kVehicleSceneFixtureXmm7, sizeof(kVehicleSceneFixtureXmm7)) == 0 &&
			memcmp(result.observedXmm8, kVehicleSceneFixtureXmm8, sizeof(kVehicleSceneFixtureXmm8)) == 0 &&
			flagsPreserved && baselinePassed &&
			g_vehicleSceneFixturePlayers.guardBefore == kVehicleSceneFixtureGuardBefore &&
			g_vehicleSceneFixturePlayers.guardAfter == kVehicleSceneFixtureGuardAfter;

		trace("Vehicle-scene hook executable fixture: label=%s index=%u helperIndex=%u "
			"baseline=%s result=%s\n",
			kVehicleSceneHookLabel,
			index,
			result.helperIndex,
			baselineApplicable ? (baselinePassed ? "passed" : "failed") : "not-applicable",
			passed ? "passed" : "failed");
		if (!passed)
		{
			FatalError("Vehicle-scene hook executable fixture failed for %s at index %u "
				"(helper=%s helperIndex=%u rsp=%s alignment=%s shadow=%s flags=%s "
				"baseline=%s address=%s underflow=%s overflow=%s prefix=%s entries=%s)",
				kVehicleSceneHookLabel, index,
				result.helperCalled ? "called" : "not-called", result.helperIndex,
				result.observedRsp == result.expectedRsp ? "restored" : "changed",
				result.helperRspAligned ? "valid" : "invalid",
				result.shadowSpaceValid ? "valid" : "invalid",
				flagsPreserved ? "preserved" : "changed",
				baselineApplicable ? (baselineEquivalent ? "equivalent" : "different") : "not-applicable",
				baselineAddressExact ? "exact" : "different",
				baselineUnderflowIntact ? "intact" : "modified",
				baselineOverflowIntact ? "intact" : "modified",
				baselinePrefixIntact ? "intact" : "modified",
				baselineEntriesIntact ? "intact" : "modified");
		}
	}

	if (!VirtualFree(baselineCode, 0, MEM_RELEASE))
	{
		FatalError("Vehicle-scene baseline fixture failed for %s "
			"(could not release executable reference storage)",
			kVehicleSceneHookLabel);
	}
}
#endif

static constexpr char kIsObjectSyncedWithPlayersStubLabel[] =
	"rdr3.net-object-is-synced-with-players";
static constexpr char kStartSynchronisingStubLabel[] =
	"rdr3.net-object-start-synchronising";
static constexpr char kDependencyThreadUpdateStubLabel[] =
	"rdr3.net-object-dependency-thread-update";

static constexpr size_t kMaximumPlayerArrayStubPatchSpan = 32;
static constexpr uint8_t kIsObjectSyncedWithPlayersBytes[] = {
	0x48, 0x8B, 0x3D, 0x54, 0x26, 0xF0, 0x02,
	0x84, 0xC0,
	0x74, 0x08,
	0x8B, 0xAF, 0x9C, 0x02, 0x00, 0x00,
	0xEB, 0x02,
	0x33, 0xED,
	0x84, 0xC0,
	0x74, 0x09,
	0x48, 0x81, 0xC7, 0x98, 0x07, 0x00, 0x00
};
static constexpr uint8_t kStartSynchronisingBytes[] = {
	0x48, 0x8B, 0x1D, 0xBC, 0x13, 0xEF, 0x02,
	0x84, 0xD2,
	0x74, 0x08,
	0x8B, 0x8B, 0x9C, 0x02, 0x00, 0x00,
	0xEB, 0x02,
	0x33, 0xC9,
	0x84, 0xD2,
	0x74, 0x09,
	0x48, 0x81, 0xC3, 0x98, 0x07, 0x00, 0x00
};
static constexpr uint8_t kDependencyThreadUpdateBytes[] = {
	0x0F, 0xB6, 0xC3,
	0x48, 0x8B, 0xB4, 0xC6, 0x80, 0x01, 0x00, 0x00,
	0x48, 0x85, 0xF6,
	0x74, 0x32
};

struct PlayerArrayStubDefinition
{
	const char* label;
	const uint8_t* expectedBytes;
	size_t patchSpan;
	size_t overwrittenSize;
	size_t successOffset;
	size_t failOffset;
	size_t removedAddOffset;
	size_t removedAddSize;
	int relayRegister;
};

static constexpr PlayerArrayStubDefinition kIsObjectSyncedWithPlayersDefinition = {
	kIsObjectSyncedWithPlayersStubLabel,
	kIsObjectSyncedWithPlayersBytes,
	std::size(kIsObjectSyncedWithPlayersBytes),
	19, 21, 19, 25, 7,
	7 // RDI is intentionally replaced by GetPlayersRemote.
};
static constexpr PlayerArrayStubDefinition kStartSynchronisingDefinition = {
	kStartSynchronisingStubLabel,
	kStartSynchronisingBytes,
	std::size(kStartSynchronisingBytes),
	19, 21, 19, 25, 7,
	3 // RBX is intentionally replaced by GetPlayersRemote.
};
static constexpr PlayerArrayStubDefinition kDependencyThreadUpdateDefinition = {
	kDependencyThreadUpdateStubLabel,
	kDependencyThreadUpdateBytes,
	std::size(kDependencyThreadUpdateBytes),
	16, 16, 66, 0, 0,
	0 // The first replayed instruction defines RAX.
};

static_assert(std::size(kIsObjectSyncedWithPlayersBytes) <= kMaximumPlayerArrayStubPatchSpan);
static_assert(std::size(kStartSynchronisingBytes) <= kMaximumPlayerArrayStubPatchSpan);
static_assert(std::size(kDependencyThreadUpdateBytes) <= kMaximumPlayerArrayStubPatchSpan);

struct PlayerArrayStubPreflight
{
	const PlayerArrayStubDefinition* definition = nullptr;
	const char* refusalReason = nullptr;
	uint8_t* target = nullptr;
	void* relay = nullptr;
	uintptr_t targetRva = std::numeric_limits<uintptr_t>::max();
	uintptr_t successRva = std::numeric_limits<uintptr_t>::max();
	uintptr_t failRva = std::numeric_limits<uintptr_t>::max();
	uint8_t originalBytes[kMaximumPlayerArrayStubPatchSpan]{};
	uint8_t replacementBytes[kMaximumPlayerArrayStubPatchSpan]{};
};

struct IsObjectSyncedWithPlayersStub : jitasm::Frontend
{
	uintptr_t getPlayersRemoteAddress = 0;
	uintptr_t getPlayerCountAddress = 0;
	uintptr_t failAddress = 0;
	uintptr_t successAddress = 0;

	void Init(uintptr_t getPlayersRemote, uintptr_t getPlayerCount, uintptr_t success, uintptr_t fail)
	{
		getPlayersRemoteAddress = getPlayersRemote;
		getPlayerCountAddress = getPlayerCount;
		successAddress = success;
		failAddress = fail;
	}

	virtual void InternalMain() override
	{
		// Entry RSP is 16-byte aligned. Keep the live RAX beyond the mandatory
		// 32-byte home space so neither helper may overwrite it.
		sub(rsp, 0x30);
		mov(qword_ptr[rsp + 0x20], rax);
		mov(r11, getPlayersRemoteAddress);
		call(r11);
		mov(rdi, rax);
		mov(rax, qword_ptr[rsp + 0x20]);
		test(al, al);
		jz("fail");
		mov(r11, getPlayerCountAddress);
		call(r11);
		mov(ebp, eax);
		mov(rax, qword_ptr[rsp + 0x20]);
		add(rsp, 0x30);
		test(al, al);
		mov(r11, successAddress);
		jmp(r11);
		L("fail");
		mov(rax, qword_ptr[rsp + 0x20]);
		add(rsp, 0x30);
		test(al, al);
		mov(r11, failAddress);
		jmp(r11);
	}
};

struct StartSynchronisingStub : jitasm::Frontend
{
	uintptr_t getPlayersRemoteAddress = 0;
	uintptr_t getPlayerCountAddress = 0;
	uintptr_t failAddress = 0;
	uintptr_t successAddress = 0;

	void Init(uintptr_t getPlayersRemote, uintptr_t getPlayerCount, uintptr_t success, uintptr_t fail)
	{
		getPlayersRemoteAddress = getPlayersRemote;
		getPlayerCountAddress = getPlayerCount;
		successAddress = success;
		failAddress = fail;
	}

	virtual void InternalMain() override
	{
		// DL remains live through both calls. Save it and RAX beyond home space;
		// the 0x30-byte frame retains 16-byte call-site alignment.
		sub(rsp, 0x30);
		mov(qword_ptr[rsp + 0x20], rax);
		mov(qword_ptr[rsp + 0x28], rdx);
		mov(r11, getPlayersRemoteAddress);
		call(r11);
		mov(rbx, rax);
		mov(rdx, qword_ptr[rsp + 0x28]);
		test(dl, dl);
		jz("fail");
		mov(r11, getPlayerCountAddress);
		call(r11);
		mov(ecx, eax);
		mov(rdx, qword_ptr[rsp + 0x28]);
		mov(rax, qword_ptr[rsp + 0x20]);
		add(rsp, 0x30);
		test(dl, dl);
		mov(r11, successAddress);
		jmp(r11);
		L("fail");
		mov(rdx, qword_ptr[rsp + 0x28]);
		mov(rax, qword_ptr[rsp + 0x20]);
		add(rsp, 0x30);
		test(dl, dl);
		mov(r11, failAddress);
		jmp(r11);
	}
};

struct DependencyThreadUpdateStub : jitasm::Frontend
{
	uintptr_t getPlayerByIndexAddress = 0;
	uintptr_t failAddress = 0;
	uintptr_t successAddress = 0;

	void Init(uintptr_t getPlayerByIndex, uintptr_t success, uintptr_t fail)
	{
		getPlayerByIndexAddress = getPlayerByIndex;
		successAddress = success;
		failAddress = fail;
	}

	virtual void InternalMain() override
	{
		// The hook enters aligned and movzx defines RAX, making RAX safe for the
		// near relay. Use the shared 0x30-byte fixture frame around full home space.
		movzx(eax, bl);
		sub(rsp, 0x30);
		mov(rcx, rax);
		mov(r11, getPlayerByIndexAddress);
		call(r11);
		add(rsp, 0x30);
		mov(rsi, rax);
		movzx(eax, bl);
		test(rsi, rsi);
		jz("fail");
		mov(r11, successAddress);
		jmp(r11);
		L("fail");
		mov(r11, failAddress);
		jmp(r11);
	}
};

static const char* ValidatePlayerArrayStubBytes(
	const PlayerArrayStubDefinition& definition,
	const uint8_t* bytes,
	size_t size)
{
	if (!bytes || size < definition.patchSpan)
	{
		return "incomplete overwritten/continuation instruction span";
	}
	if (memcmp(bytes, definition.expectedBytes, definition.overwrittenSize) != 0)
	{
		return "overwritten instruction sequence does not match RDR2 1491.50";
	}
	if (memcmp(bytes + definition.overwrittenSize,
			definition.expectedBytes + definition.overwrittenSize,
			definition.patchSpan - definition.overwrittenSize) != 0)
	{
		return "branch target or continuation instruction shape does not match RDR2 1491.50";
	}
	return nullptr;
}

static bool BeginPlayerArrayStubApplication(
	const PlayerArrayStubPreflight& preflight,
	bool* applicationEntered)
{
	if (preflight.refusalReason)
	{
		return false;
	}
	if (applicationEntered)
	{
		*applicationEntered = true;
	}
	return true;
}

static bool CheckedAddAddress(uintptr_t address, size_t offset, uintptr_t* result)
{
	if (!result || offset > std::numeric_limits<uintptr_t>::max() - address)
	{
		return false;
	}
	*result = address + offset;
	return true;
}

static bool ResolveRelativeCallTarget(const uint8_t* callInstruction, uintptr_t* target)
{
	if (!callInstruction || !target ||
		!ValidateExecutableRange(callInstruction, 5, nullptr) ||
		callInstruction[0] != 0xE8)
	{
		return false;
	}
	uintptr_t nextInstruction = 0;
	if (!CheckedAddAddress(reinterpret_cast<uintptr_t>(callInstruction), 5, &nextInstruction))
	{
		return false;
	}
	int32_t displacement = 0;
	memcpy(&displacement, callInstruction + 1, sizeof(displacement));
	if (displacement >= 0)
	{
		return CheckedAddAddress(nextInstruction, static_cast<uint32_t>(displacement), target);
	}
	const uint64_t distance = static_cast<uint64_t>(-static_cast<int64_t>(displacement));
	if (distance > nextInstruction)
	{
		return false;
	}
	*target = nextInstruction - static_cast<uintptr_t>(distance);
	return true;
}

static bool BuildPlayerArrayStubRelativeJump(
	uintptr_t source,
	uintptr_t destination,
	int32_t* relativeJump)
{
	if (!relativeJump)
	{
		return false;
	}
	uintptr_t jumpEnd = 0;
	if (!CheckedAddAddress(source, 5, &jumpEnd))
	{
		return false;
	}
	int64_t displacement = 0;
	if (destination >= jumpEnd)
	{
		const uint64_t distance = destination - jumpEnd;
		if (distance > static_cast<uint64_t>(std::numeric_limits<int32_t>::max()))
		{
			return false;
		}
		displacement = static_cast<int64_t>(distance);
	}
	else
	{
		const uint64_t distance = jumpEnd - destination;
		const uint64_t maximumNegativeDistance =
			static_cast<uint64_t>(std::numeric_limits<int32_t>::max()) + 1;
		if (distance > maximumNegativeDistance)
		{
			return false;
		}
		displacement = -static_cast<int64_t>(distance);
	}
	*relativeJump = static_cast<int32_t>(displacement);
	return true;
}

static const char* ValidatePlayerArrayStubRelay(
	const PlayerArrayStubDefinition& definition,
	const void* relay,
	const void* generatedStub)
{
	if (definition.relayRegister < 0 || definition.relayRegister >= 8)
	{
		return "relay register is outside the supported RAX-RDI range";
	}
	if (!ValidateExecutableRange(relay, 12, nullptr) ||
		!ValidateExecutableRange(generatedStub, 1, nullptr))
	{
		return "generated helper stub or near relay is not committed executable memory";
	}

	const auto relayBytes = static_cast<const uint8_t*>(relay);
	if (relayBytes[0] != 0x48 ||
		relayBytes[1] != static_cast<uint8_t>(0xB8 | definition.relayRegister) ||
		relayBytes[10] != 0xFF ||
		relayBytes[11] != static_cast<uint8_t>(0xE0 | definition.relayRegister))
	{
		return "near relay does not use the validated mov/jmp register shape";
	}

	uintptr_t relayTarget = 0;
	memcpy(&relayTarget, relayBytes + 2, sizeof(relayTarget));
	if (relayTarget != reinterpret_cast<uintptr_t>(generatedStub))
	{
		return "near relay does not target the generated helper stub";
	}

	return nullptr;
}

static PlayerArrayStubPreflight PreparePlayerArrayStub(
	const PlayerArrayStubDefinition& definition,
	uint8_t* target,
	void* relay,
	void* generatedStub)
{
	PlayerArrayStubPreflight preflight;
	preflight.definition = &definition;
	preflight.target = target;
	preflight.relay = relay;
	uintptr_t allocationBase = 0;
	if (!ValidateExecutableRange(target, definition.patchSpan, &allocationBase))
	{
		preflight.refusalReason =
			"target and patched continuation span are not committed executable memory";
		return preflight;
	}
	const uintptr_t targetAddress = reinterpret_cast<uintptr_t>(target);
	if (targetAddress < allocationBase)
	{
		preflight.refusalReason = "target address precedes its module allocation base";
		return preflight;
	}
	preflight.targetRva = targetAddress - allocationBase;
	preflight.refusalReason = ValidatePlayerArrayStubBytes(definition, target, definition.patchSpan);
	if (preflight.refusalReason)
	{
		return preflight;
	}
	uintptr_t successAddress = 0;
	uintptr_t failAddress = 0;
	if (!CheckedAddAddress(targetAddress, definition.successOffset, &successAddress) ||
		!CheckedAddAddress(targetAddress, definition.failOffset, &failAddress))
	{
		preflight.refusalReason = "success/fail continuation address calculation overflows";
		return preflight;
	}
	uintptr_t successAllocationBase = 0;
	uintptr_t failAllocationBase = 0;
	if (!ValidateExecutableRange(reinterpret_cast<void*>(successAddress), 1, &successAllocationBase) ||
		!ValidateExecutableRange(reinterpret_cast<void*>(failAddress), 1, &failAllocationBase) ||
		successAllocationBase != allocationBase || failAllocationBase != allocationBase)
	{
		preflight.refusalReason =
			"success/fail continuations are not executable addresses in the target module";
		return preflight;
	}
	preflight.successRva = successAddress - allocationBase;
	preflight.failRva = failAddress - allocationBase;
	preflight.refusalReason = ValidatePlayerArrayStubRelay(
		definition, relay, generatedStub);
	if (preflight.refusalReason)
	{
		return preflight;
	}
	int32_t relativeJump = 0;
	if (!BuildPlayerArrayStubRelativeJump(targetAddress,
			reinterpret_cast<uintptr_t>(relay), &relativeJump))
	{
		preflight.refusalReason = "near-relay jump displacement does not fit in rel32";
		return preflight;
	}
	memcpy(preflight.originalBytes, target, definition.patchSpan);
	memcpy(preflight.replacementBytes, target, definition.patchSpan);
	memset(preflight.replacementBytes, 0x90, definition.overwrittenSize);
	preflight.replacementBytes[0] = 0xE9;
	memcpy(preflight.replacementBytes + 1, &relativeJump, sizeof(relativeJump));
	if (definition.removedAddSize)
	{
		if (definition.removedAddOffset > definition.patchSpan ||
			definition.removedAddSize > definition.patchSpan - definition.removedAddOffset)
		{
			preflight.refusalReason = "removed add-instruction range exceeds the validated patch span";
			return preflight;
		}
		memset(preflight.replacementBytes + definition.removedAddOffset,
			0x90, definition.removedAddSize);
	}
	return preflight;
}

static void RefusePlayerArrayStub(const PlayerArrayStubPreflight& preflight)
{
	const char* label = preflight.definition ? preflight.definition->label :
		"rdr3.player-array-stub.unknown";
	const char* reason = preflight.refusalReason ? preflight.refusalReason :
		"unspecified refusal";
	if (preflight.targetRva != std::numeric_limits<uintptr_t>::max())
	{
		trace("Player-array stub preflight: label=%s targetRva=0x%llx result=%s\n",
			label, static_cast<unsigned long long>(preflight.targetRva), reason);
		FatalError("Player-array stub preflight refused for %s at module RVA 0x%llx: %s",
			label, static_cast<unsigned long long>(preflight.targetRva), reason);
	}
	else
	{
		trace("Player-array stub preflight: label=%s targetRva=unavailable result=%s\n",
			label, reason);
		FatalError("Player-array stub preflight refused for %s at module RVA unavailable: %s",
			label, reason);
	}
}

static bool ApplyPlayerArrayStubBatch(PlayerArrayStubPreflight* const* preflights, size_t count)
{
	if (!preflights || count == 0 || count > 3)
	{
		return false;
	}
	for (size_t index = 0; index < count; ++index)
	{
		auto& preflight = *preflights[index];
		if (preflight.refusalReason ||
			memcmp(preflight.target, preflight.originalBytes,
				preflight.definition->patchSpan) != 0)
		{
			preflight.refusalReason = preflight.refusalReason ? preflight.refusalReason :
				"validated instruction bytes changed before application";
			RefusePlayerArrayStub(preflight);
			return false;
		}
	}
	bool applicationEntered = false;
	for (size_t index = 0; index < count; ++index)
	{
		if (!BeginPlayerArrayStubApplication(*preflights[index], &applicationEntered))
		{
			RefusePlayerArrayStub(*preflights[index]);
			return false;
		}
	}
	if (!applicationEntered)
	{
		return false;
	}
	DWORD oldProtections[3]{};
	size_t protectedCount = 0;
	for (; protectedCount < count; ++protectedCount)
	{
		auto& preflight = *preflights[protectedCount];
		if (!VirtualProtect(preflight.target, preflight.definition->patchSpan,
				PAGE_EXECUTE_READWRITE, &oldProtections[protectedCount]))
		{
			preflight.refusalReason = "failed to make validated instruction span writable";
			for (size_t restoreIndex = 0; restoreIndex < protectedCount; ++restoreIndex)
			{
				DWORD ignoredProtection = 0;
				VirtualProtect(preflights[restoreIndex]->target,
					preflights[restoreIndex]->definition->patchSpan,
					oldProtections[restoreIndex], &ignoredProtection);
			}
			RefusePlayerArrayStub(preflight);
			return false;
		}
	}
	for (size_t index = 0; index < count; ++index)
	{
		auto& preflight = *preflights[index];
		memcpy(preflight.target, preflight.replacementBytes,
			preflight.definition->patchSpan);
	}
	bool applicationSucceeded = true;
	for (size_t index = 0; index < count; ++index)
	{
		auto& preflight = *preflights[index];
		const BOOL cacheFlushed = FlushInstructionCache(GetCurrentProcess(),
			preflight.target, preflight.definition->patchSpan);
		DWORD ignoredProtection = 0;
		const BOOL protectionRestored = VirtualProtect(preflight.target,
			preflight.definition->patchSpan, oldProtections[index], &ignoredProtection);
		if (!cacheFlushed || !protectionRestored)
		{
			applicationSucceeded = false;
			FatalError("Player-array stub application failed for %s at module RVA 0x%llx "
				"(instructionCache=%s protectionRestore=%s)",
				preflight.definition->label,
				static_cast<unsigned long long>(preflight.targetRva),
				cacheFlushed ? "flushed" : "failed",
				protectionRestored ? "restored" : "failed");
		}
	}
	return applicationSucceeded;
}

#ifdef _DEBUG
enum class PlayerArrayStubFixtureKind
{
	IsObjectSyncedWithPlayers,
	StartSynchronising,
	DependencyThreadUpdate
};

struct PlayerArrayStubFixtureResult
{
	uintptr_t expectedRsp;
	uintptr_t observedRsp;
	uintptr_t playersHelperRsp;
	uintptr_t countHelperRsp;
	uintptr_t lookupHelperRsp;
	uint64_t expectedFlags;
	uint64_t observedFlags;
	uint64_t observedRax;
	uint64_t observedRcx;
	uint64_t observedRdx;
	uint64_t observedRbx;
	uint64_t observedRbp;
	uint64_t observedRsi;
	uint64_t observedRdi;
	uint64_t observedR12;
	uint64_t observedR13;
	uint64_t observedR14;
	uint64_t observedR15;
	uint64_t stackGuardLow;
	uint64_t stackGuardHigh;
	uint64_t homeSpace[4];
	uint8_t observedXmm6[16];
	uint8_t observedXmm7[16];
	uint32_t playersCalls;
	uint32_t countCalls;
	uint32_t lookupCalls;
	uint8_t lookupIndex;
	uint8_t branch;
};

static constexpr uint8_t kPlayerArrayStubFixtureSuccessBranch = 1;
static constexpr uint8_t kPlayerArrayStubFixtureFailBranch = 2;
static constexpr uint64_t kPlayerArrayStubFixtureStackGuardLow = 0x1055AA55AA55AA01;
static constexpr uint64_t kPlayerArrayStubFixtureStackGuardHigh = 0x20AA55AA55AA5520;
static constexpr uint64_t kPlayerArrayStubFixtureHomeSpace[] = {
	0x3141592653589793, 0x2718281828459045,
	0x1123581321345589, 0x8877665544332211
};
static constexpr uint64_t kPlayerArrayStubFixtureRax = 0xA1A2A3A4A5A6A700;
static constexpr uint64_t kPlayerArrayStubFixtureRcx = 0xC1C2C3C4C5C6C7C8;
static constexpr uint64_t kPlayerArrayStubFixtureRdx = 0xD1D2D3D4D5D6D700;
static constexpr uint64_t kPlayerArrayStubFixtureRbx = 0xB1B2B3B4B5B6B700;
static constexpr uint64_t kPlayerArrayStubFixtureRbp = 0x5152535455565758;
static constexpr uint64_t kPlayerArrayStubFixtureRsi = 0x6162636465666768;
static constexpr uint64_t kPlayerArrayStubFixtureRdi = 0x7172737475767778;
static constexpr uint64_t kPlayerArrayStubFixtureR12 = 0x1212121212121212;
static constexpr uint64_t kPlayerArrayStubFixtureR13 = 0x1313131313131313;
static constexpr uint64_t kPlayerArrayStubFixtureR14 = 0x1414141414141414;
static constexpr uint64_t kPlayerArrayStubFixtureR15 = 0x1515151515151515;
static constexpr uint64_t kPlayerArrayStubFixtureFlagMask = 0xCC5; // OF, DF, SF, ZF, PF, CF
static constexpr size_t kPlayerArrayStubFixtureFrameSize = 0xA8;
static constexpr size_t kPlayerArrayStubFixtureHookRspOffset = 0x60;

alignas(16) static const uint8_t kPlayerArrayStubFixtureXmm6[16] = {
	0x06, 0x16, 0x26, 0x36, 0x46, 0x56, 0x66, 0x76,
	0x86, 0x96, 0xA6, 0xB6, 0xC6, 0xD6, 0xE6, 0xF6
};
alignas(16) static const uint8_t kPlayerArrayStubFixtureXmm7[16] = {
	0x07, 0x17, 0x27, 0x37, 0x47, 0x57, 0x67, 0x77,
	0x87, 0x97, 0xA7, 0xB7, 0xC7, 0xD7, 0xE7, 0xF7
};

static PlayerArrayStubFixtureResult g_playerArrayStubFixtureResult;
static CNetGamePlayer* g_playerArrayStubFixturePlayers[4];
static uint8_t g_playerArrayStubFixturePlayerStorage[4];
static CNetGamePlayer** g_playerArrayStubFixturePlayersReturn;
static CNetGamePlayer* g_playerArrayStubFixtureLookupReturn;
static int g_playerArrayStubFixtureCountReturn;

__declspec(noinline) static CNetGamePlayer** PlayerArrayStubFixtureGetPlayersRemote()
{
	++g_playerArrayStubFixtureResult.playersCalls;
	return g_playerArrayStubFixturePlayersReturn;
}

__declspec(noinline) static int PlayerArrayStubFixtureGetPlayerCount()
{
	++g_playerArrayStubFixtureResult.countCalls;
	return g_playerArrayStubFixtureCountReturn;
}

__declspec(noinline) static CNetGamePlayer* PlayerArrayStubFixtureGetPlayerByIndex(uint8_t index)
{
	++g_playerArrayStubFixtureResult.lookupCalls;
	g_playerArrayStubFixtureResult.lookupIndex = index;
	return g_playerArrayStubFixtureLookupReturn;
}

struct PlayerArrayStubFixtureHelperThunk : jitasm::Frontend
{
	uintptr_t helperAddress = 0;
	intptr_t helperRspOffset = 0;

	void Init(uintptr_t helper, intptr_t rspOffset)
	{
		helperAddress = helper;
		helperRspOffset = rspOffset;
	}

	virtual void InternalMain() override
	{
		mov(r10, reinterpret_cast<uintptr_t>(&g_playerArrayStubFixtureResult));
		mov(qword_ptr[r10 + helperRspOffset], rsp);

		mov(r11, kPlayerArrayStubFixtureHomeSpace[0]);
		mov(qword_ptr[rsp + 0x08], r11);
		mov(r11, kPlayerArrayStubFixtureHomeSpace[1]);
		mov(qword_ptr[rsp + 0x10], r11);
		mov(r11, kPlayerArrayStubFixtureHomeSpace[2]);
		mov(qword_ptr[rsp + 0x18], r11);
		mov(r11, kPlayerArrayStubFixtureHomeSpace[3]);
		mov(qword_ptr[rsp + 0x20], r11);

		// The injected path reaches a real C++ helper with its own valid home
		// space. Afterwards it deterministically clobbers caller-volatile state.
		sub(rsp, 0x28);
		mov(r11, helperAddress);
		call(r11);
		add(rsp, 0x28);
		mov(rcx, 0xC0C1C2C3C4C5C6C7);
		mov(rdx, 0xD0D1D2D3D4D5D6D7);
		mov(r8, 0x8081828384858687);
		mov(r9, 0x9091929394959697);
		mov(r10, 0xA0A1A2A3A4A5A6A7);
		mov(r11, 0xB0B1B2B3B4B5B6B7);
		stc();
		ret();
	}
};

struct PlayerArrayStubFixtureContinuation : jitasm::Frontend
{
	uint8_t branch = 0;

	void Init(uint8_t selectedBranch)
	{
		branch = selectedBranch;
	}

	virtual void InternalMain() override
	{
		mov(r11, rdx);
		pushfq();
		pop(rdx);
		mov(r10, reinterpret_cast<uintptr_t>(&g_playerArrayStubFixtureResult));
		mov(qword_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, observedFlags)], rdx);
		mov(qword_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, observedRdx)], r11);
		mov(qword_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, observedRsp)], rsp);
		mov(qword_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, observedRax)], rax);
		mov(qword_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, observedRcx)], rcx);
		mov(qword_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, observedRbx)], rbx);
		mov(qword_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, observedRbp)], rbp);
		mov(qword_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, observedRsi)], rsi);
		mov(qword_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, observedRdi)], rdi);
		mov(qword_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, observedR12)], r12);
		mov(qword_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, observedR13)], r13);
		mov(qword_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, observedR14)], r14);
		mov(qword_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, observedR15)], r15);
		mov(rdx, qword_ptr[rsp - 0x40]);
		mov(qword_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, stackGuardLow)], rdx);
		mov(rdx, qword_ptr[rsp + 0x08]);
		mov(qword_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, stackGuardHigh)], rdx);
		mov(rdx, qword_ptr[rsp - 0x30]);
		mov(qword_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, homeSpace) + 0x00], rdx);
		mov(rdx, qword_ptr[rsp - 0x28]);
		mov(qword_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, homeSpace) + 0x08], rdx);
		mov(rdx, qword_ptr[rsp - 0x20]);
		mov(qword_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, homeSpace) + 0x10], rdx);
		mov(rdx, qword_ptr[rsp - 0x18]);
		mov(qword_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, homeSpace) + 0x18], rdx);
		movdqu(xmmword_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, observedXmm6)], xmm6);
		movdqu(xmmword_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, observedXmm7)], xmm7);
		mov(eax, static_cast<uint32_t>(branch));
		mov(byte_ptr[r10 + offsetof(PlayerArrayStubFixtureResult, branch)], al);

		sub(rsp, kPlayerArrayStubFixtureHookRspOffset);
		movdqu(xmm6, xmmword_ptr[rsp + 0x00]);
		movdqu(xmm7, xmmword_ptr[rsp + 0x10]);
		add(rsp, kPlayerArrayStubFixtureFrameSize);
		pop(r15);
		pop(r14);
		pop(r13);
		pop(r12);
		pop(rdi);
		pop(rsi);
		pop(rbp);
		pop(rbx);
		ret();
	}
};

struct PlayerArrayStubFixtureEntry : jitasm::Frontend
{
	uintptr_t targetAddress = 0;
	PlayerArrayStubFixtureKind kind = PlayerArrayStubFixtureKind::IsObjectSyncedWithPlayers;

	void Init(uintptr_t target, PlayerArrayStubFixtureKind stubKind)
	{
		targetAddress = target;
		kind = stubKind;
	}

	virtual void InternalMain() override
	{
		// Signature: void(uint8_t input, uintptr_t expectedTestValue).
		and(ecx, 0xFF);
		mov(r11, rcx);
		mov(r9, rdx);
		push(rbx);
		push(rbp);
		push(rsi);
		push(rdi);
		push(r12);
		push(r13);
		push(r14);
		push(r15);
		sub(rsp, kPlayerArrayStubFixtureFrameSize);
		movdqu(xmmword_ptr[rsp + 0x00], xmm6);
		movdqu(xmmword_ptr[rsp + 0x10], xmm7);
		mov(r10, kPlayerArrayStubFixtureStackGuardLow);
		mov(qword_ptr[rsp + 0x20], r10);
		mov(r10, kPlayerArrayStubFixtureStackGuardHigh);
		mov(qword_ptr[rsp + 0x68], r10);
		mov(r10, 0);
		mov(qword_ptr[rsp + 0x30], r10);
		mov(qword_ptr[rsp + 0x38], r10);
		mov(qword_ptr[rsp + 0x40], r10);
		mov(qword_ptr[rsp + 0x48], r10);
		mov(r10, reinterpret_cast<uintptr_t>(kPlayerArrayStubFixtureXmm6));
		movdqu(xmm6, xmmword_ptr[r10]);
		mov(r10, reinterpret_cast<uintptr_t>(kPlayerArrayStubFixtureXmm7));
		movdqu(xmm7, xmmword_ptr[r10]);
		add(rsp, kPlayerArrayStubFixtureHookRspOffset);

		mov(rax, kPlayerArrayStubFixtureRax);
		mov(rdx, kPlayerArrayStubFixtureRdx);
		mov(rbx, kPlayerArrayStubFixtureRbx);
		if (kind == PlayerArrayStubFixtureKind::IsObjectSyncedWithPlayers)
		{
			or(rax, r11);
		}
		else if (kind == PlayerArrayStubFixtureKind::StartSynchronising)
		{
			or(rdx, r11);
		}
		else
		{
			or(rbx, r11);
		}
		mov(rcx, kPlayerArrayStubFixtureRcx);
		mov(rbp, kPlayerArrayStubFixtureRbp);
		mov(rsi, kPlayerArrayStubFixtureRsi);
		mov(rdi, kPlayerArrayStubFixtureRdi);
		mov(r12, kPlayerArrayStubFixtureR12);
		mov(r13, kPlayerArrayStubFixtureR13);
		mov(r14, kPlayerArrayStubFixtureR14);
		mov(r15, kPlayerArrayStubFixtureR15);

		cld();
		if (kind == PlayerArrayStubFixtureKind::IsObjectSyncedWithPlayers)
		{
			test(al, al);
		}
		else if (kind == PlayerArrayStubFixtureKind::StartSynchronising)
		{
			test(dl, dl);
		}
		else
		{
			test(r9, r9);
		}
		pushfq();
		pop(r10);
		mov(r11, reinterpret_cast<uintptr_t>(&g_playerArrayStubFixtureResult));
		mov(qword_ptr[r11 + offsetof(PlayerArrayStubFixtureResult, expectedFlags)], r10);
		mov(qword_ptr[r11 + offsetof(PlayerArrayStubFixtureResult, expectedRsp)], rsp);
		mov(r11, targetAddress);
		jmp(r11);
	}
};

static bool PlayerArrayStubFixtureCommonPassed(
	const PlayerArrayStubFixtureResult& result,
	uint8_t expectedBranch,
	bool expectPlayers,
	bool expectCount,
	bool expectLookup)
{
	bool homeSpaceValid = true;
	for (size_t index = 0; index < std::size(kPlayerArrayStubFixtureHomeSpace); ++index)
	{
		homeSpaceValid = homeSpaceValid &&
			result.homeSpace[index] == kPlayerArrayStubFixtureHomeSpace[index];
	}
	const bool helpersAligned =
		(!expectPlayers || (result.playersHelperRsp & 0xF) == 8) &&
		(!expectCount || (result.countHelperRsp & 0xF) == 8) &&
		(!expectLookup || (result.lookupHelperRsp & 0xF) == 8);
	return result.observedRsp == result.expectedRsp &&
		result.stackGuardLow == kPlayerArrayStubFixtureStackGuardLow &&
		result.stackGuardHigh == kPlayerArrayStubFixtureStackGuardHigh &&
		homeSpaceValid && helpersAligned &&
		(result.observedFlags & kPlayerArrayStubFixtureFlagMask) ==
			(result.expectedFlags & kPlayerArrayStubFixtureFlagMask) &&
		result.branch == expectedBranch &&
		memcmp(result.observedXmm6, kPlayerArrayStubFixtureXmm6, 16) == 0 &&
		memcmp(result.observedXmm7, kPlayerArrayStubFixtureXmm7, 16) == 0 &&
		result.observedR12 == kPlayerArrayStubFixtureR12 &&
		result.observedR13 == kPlayerArrayStubFixtureR13 &&
		result.observedR14 == kPlayerArrayStubFixtureR14 &&
		result.observedR15 == kPlayerArrayStubFixtureR15;
}

static void ReportPlayerArrayStubFixture(
	const char* label,
	const char* testCase,
	bool passed)
{
	const auto& result = g_playerArrayStubFixtureResult;
	trace("Player-array stub fixture: label=%s case=%s rsp=%s alignment=%s home=%s "
		"guards=%s gpr=%s xmm=%s flags=%s result=%s\n",
		label, testCase,
		result.observedRsp == result.expectedRsp ? "restored" : "changed",
		(((result.playersHelperRsp | result.countHelperRsp | result.lookupHelperRsp) & 0xF) == 8) ?
			"valid" : "invalid",
		memcmp(result.homeSpace, kPlayerArrayStubFixtureHomeSpace,
			sizeof(kPlayerArrayStubFixtureHomeSpace)) == 0 ? "valid" : "invalid",
		result.stackGuardLow == kPlayerArrayStubFixtureStackGuardLow &&
			result.stackGuardHigh == kPlayerArrayStubFixtureStackGuardHigh ? "intact" : "changed",
		passed ? "valid" : "invalid",
		memcmp(result.observedXmm6, kPlayerArrayStubFixtureXmm6, 16) == 0 &&
			memcmp(result.observedXmm7, kPlayerArrayStubFixtureXmm7, 16) == 0 ?
			"preserved" : "changed",
		(result.observedFlags & kPlayerArrayStubFixtureFlagMask) ==
			(result.expectedFlags & kPlayerArrayStubFixtureFlagMask) ? "exact" : "changed",
		passed ? "passed" : "failed");
	if (!passed)
	{
		FatalError("Player-array stub executable fixture failed for %s (%s)", label, testCase);
	}
}

static void RunPlayerArrayStubNegativeFixture(
	const PlayerArrayStubDefinition& definition,
	size_t mutationOffset)
{
	uint8_t fixture[kMaximumPlayerArrayStubPatchSpan]{};
	memcpy(fixture, definition.expectedBytes, definition.patchSpan);
	fixture[mutationOffset] ^= 0x01;
	uint8_t before[kMaximumPlayerArrayStubPatchSpan]{};
	memcpy(before, fixture, definition.patchSpan);
	PlayerArrayStubPreflight preflight;
	preflight.definition = &definition;
	preflight.refusalReason = ValidatePlayerArrayStubBytes(
		definition, fixture, definition.patchSpan);
	bool applicationEntered = false;
	const bool accepted = BeginPlayerArrayStubApplication(preflight, &applicationEntered);
	const bool unchanged = memcmp(before, fixture, definition.patchSpan) == 0;
	const bool passed = preflight.refusalReason && !accepted && !applicationEntered && unchanged;
	trace("Player-array stub negative fixture: label=%s result=%s unchanged=%s "
		"applicationEntered=%s\n",
		definition.label,
		preflight.refusalReason ? preflight.refusalReason : "unexpectedly validated",
		unchanged ? "true" : "false",
		applicationEntered ? "true" : "false");
	if (!passed)
	{
		FatalError("Player-array stub negative fixture failed for %s", definition.label);
	}
}

static void RunPlayerArrayStubExecutableFixtures()
{
	g_playerArrayStubFixturePlayersReturn = g_playerArrayStubFixturePlayers;
	g_playerArrayStubFixturePlayers[0] =
		reinterpret_cast<CNetGamePlayer*>(&g_playerArrayStubFixturePlayerStorage[0]);
	g_playerArrayStubFixtureCountReturn = 73;

	static PlayerArrayStubFixtureHelperThunk playersHelper;
	static PlayerArrayStubFixtureHelperThunk countHelper;
	static PlayerArrayStubFixtureHelperThunk lookupHelper;
	playersHelper.Init(reinterpret_cast<uintptr_t>(&PlayerArrayStubFixtureGetPlayersRemote),
		offsetof(PlayerArrayStubFixtureResult, playersHelperRsp));
	countHelper.Init(reinterpret_cast<uintptr_t>(&PlayerArrayStubFixtureGetPlayerCount),
		offsetof(PlayerArrayStubFixtureResult, countHelperRsp));
	lookupHelper.Init(reinterpret_cast<uintptr_t>(&PlayerArrayStubFixtureGetPlayerByIndex),
		offsetof(PlayerArrayStubFixtureResult, lookupHelperRsp));

	static PlayerArrayStubFixtureContinuation successContinuation;
	static PlayerArrayStubFixtureContinuation failContinuation;
	successContinuation.Init(kPlayerArrayStubFixtureSuccessBranch);
	failContinuation.Init(kPlayerArrayStubFixtureFailBranch);

	static IsObjectSyncedWithPlayersStub isObjectStub;
	static StartSynchronisingStub startStub;
	static DependencyThreadUpdateStub dependencyStub;
	isObjectStub.Init(reinterpret_cast<uintptr_t>(playersHelper.GetCode()),
		reinterpret_cast<uintptr_t>(countHelper.GetCode()),
		reinterpret_cast<uintptr_t>(successContinuation.GetCode()),
		reinterpret_cast<uintptr_t>(failContinuation.GetCode()));
	startStub.Init(reinterpret_cast<uintptr_t>(playersHelper.GetCode()),
		reinterpret_cast<uintptr_t>(countHelper.GetCode()),
		reinterpret_cast<uintptr_t>(successContinuation.GetCode()),
		reinterpret_cast<uintptr_t>(failContinuation.GetCode()));
	dependencyStub.Init(reinterpret_cast<uintptr_t>(lookupHelper.GetCode()),
		reinterpret_cast<uintptr_t>(successContinuation.GetCode()),
		reinterpret_cast<uintptr_t>(failContinuation.GetCode()));

	static PlayerArrayStubFixtureEntry isObjectEntry;
	static PlayerArrayStubFixtureEntry startEntry;
	static PlayerArrayStubFixtureEntry dependencyEntry;
	isObjectEntry.Init(reinterpret_cast<uintptr_t>(isObjectStub.GetCode()),
		PlayerArrayStubFixtureKind::IsObjectSyncedWithPlayers);
	startEntry.Init(reinterpret_cast<uintptr_t>(startStub.GetCode()),
		PlayerArrayStubFixtureKind::StartSynchronising);
	dependencyEntry.Init(reinterpret_cast<uintptr_t>(dependencyStub.GetCode()),
		PlayerArrayStubFixtureKind::DependencyThreadUpdate);
	using FixtureEntry = void(*)(uint8_t, uintptr_t);

	for (uint8_t enabled : { uint8_t(0), uint8_t(1) })
	{
		g_playerArrayStubFixtureResult = {};
		reinterpret_cast<FixtureEntry>(isObjectEntry.GetCode())(enabled, enabled);
		const bool success = enabled != 0;
		const bool passed = PlayerArrayStubFixtureCommonPassed(
			g_playerArrayStubFixtureResult,
			success ? kPlayerArrayStubFixtureSuccessBranch : kPlayerArrayStubFixtureFailBranch,
			true, success, false) &&
			g_playerArrayStubFixtureResult.playersCalls == 1 &&
			g_playerArrayStubFixtureResult.countCalls == (success ? 1u : 0u) &&
			g_playerArrayStubFixtureResult.observedRax == (kPlayerArrayStubFixtureRax | enabled) &&
			g_playerArrayStubFixtureResult.observedRdi ==
				reinterpret_cast<uintptr_t>(g_playerArrayStubFixturePlayersReturn) &&
			g_playerArrayStubFixtureResult.observedRbp ==
				(success ? static_cast<uint32_t>(g_playerArrayStubFixtureCountReturn) :
				kPlayerArrayStubFixtureRbp) &&
			g_playerArrayStubFixtureResult.observedRbx == kPlayerArrayStubFixtureRbx &&
			g_playerArrayStubFixtureResult.observedRsi == kPlayerArrayStubFixtureRsi;
		ReportPlayerArrayStubFixture(kIsObjectSyncedWithPlayersStubLabel,
			success ? "success" : "fail", passed);
	}

	for (uint8_t enabled : { uint8_t(0), uint8_t(1) })
	{
		g_playerArrayStubFixtureResult = {};
		reinterpret_cast<FixtureEntry>(startEntry.GetCode())(enabled, enabled);
		const bool success = enabled != 0;
		const bool passed = PlayerArrayStubFixtureCommonPassed(
			g_playerArrayStubFixtureResult,
			success ? kPlayerArrayStubFixtureSuccessBranch : kPlayerArrayStubFixtureFailBranch,
			true, success, false) &&
			g_playerArrayStubFixtureResult.playersCalls == 1 &&
			g_playerArrayStubFixtureResult.countCalls == (success ? 1u : 0u) &&
			g_playerArrayStubFixtureResult.observedRax == kPlayerArrayStubFixtureRax &&
			g_playerArrayStubFixtureResult.observedRdx == (kPlayerArrayStubFixtureRdx | enabled) &&
			g_playerArrayStubFixtureResult.observedRbx ==
				reinterpret_cast<uintptr_t>(g_playerArrayStubFixturePlayersReturn) &&
			g_playerArrayStubFixtureResult.observedRsi == kPlayerArrayStubFixtureRsi &&
			g_playerArrayStubFixtureResult.observedRdi == kPlayerArrayStubFixtureRdi &&
			g_playerArrayStubFixtureResult.observedRbp == kPlayerArrayStubFixtureRbp &&
			(!success || g_playerArrayStubFixtureResult.observedRcx ==
				static_cast<uint32_t>(g_playerArrayStubFixtureCountReturn));
		ReportPlayerArrayStubFixture(kStartSynchronisingStubLabel,
			success ? "success" : "fail", passed);
	}

	for (CNetGamePlayer* lookupResult : {
		static_cast<CNetGamePlayer*>(nullptr),
		reinterpret_cast<CNetGamePlayer*>(&g_playerArrayStubFixturePlayerStorage[1]) })
	{
		constexpr uint8_t kIndex = 127;
		g_playerArrayStubFixtureResult = {};
		g_playerArrayStubFixtureLookupReturn = lookupResult;
		reinterpret_cast<FixtureEntry>(dependencyEntry.GetCode())(
			kIndex, reinterpret_cast<uintptr_t>(lookupResult));
		const bool success = lookupResult != nullptr;
		const bool passed = PlayerArrayStubFixtureCommonPassed(
			g_playerArrayStubFixtureResult,
			success ? kPlayerArrayStubFixtureSuccessBranch : kPlayerArrayStubFixtureFailBranch,
			false, false, true) &&
			g_playerArrayStubFixtureResult.lookupCalls == 1 &&
			g_playerArrayStubFixtureResult.lookupIndex == kIndex &&
			g_playerArrayStubFixtureResult.observedRax == kIndex &&
			g_playerArrayStubFixtureResult.observedRsi == reinterpret_cast<uintptr_t>(lookupResult) &&
			g_playerArrayStubFixtureResult.observedRbx == (kPlayerArrayStubFixtureRbx | kIndex) &&
			g_playerArrayStubFixtureResult.observedRbp == kPlayerArrayStubFixtureRbp &&
			g_playerArrayStubFixtureResult.observedRdi == kPlayerArrayStubFixtureRdi;
		ReportPlayerArrayStubFixture(kDependencyThreadUpdateStubLabel,
			success ? "success" : "fail", passed);
	}
}
#endif

static bool InstallRdrPlayerArrayHelperStubs()
{
	auto isObjectPattern = hook::pattern(
		"E8 ? ? ? ? 3A C3 74 ? B3 ? 8A C3 48 83 C4 ? 5B C3 40 53 48 83 EC ? 48 8B 01");
	auto startSynchronisingPattern = hook::pattern("8A 15 ? ? ? ? 44 8A F8");
	auto dependencyThreadUpdatePattern = hook::pattern("0F B6 C3 48 8B B4 C6");

	struct PatternCheck
	{
		const PlayerArrayStubDefinition* definition;
		size_t count;
	};
	const PatternCheck patternChecks[] = {
		{ &kIsObjectSyncedWithPlayersDefinition, isObjectPattern.size() },
		{ &kStartSynchronisingDefinition, startSynchronisingPattern.size() },
		{ &kDependencyThreadUpdateDefinition, dependencyThreadUpdatePattern.size() }
	};
	for (const auto& check : patternChecks)
	{
		if (check.count != 1)
		{
			PlayerArrayStubPreflight preflight;
			preflight.definition = check.definition;
			preflight.refusalReason =
				check.count == 0 ? "hook pattern was not found" : "hook pattern is not unique";
			RefusePlayerArrayStub(preflight);
			return false;
		}
	}

	uintptr_t isObjectFunction = 0;
	auto isObjectCall = isObjectPattern.get(0).get<uint8_t>();
	if (!ResolveRelativeCallTarget(isObjectCall, &isObjectFunction))
	{
		PlayerArrayStubPreflight preflight;
		preflight.definition = &kIsObjectSyncedWithPlayersDefinition;
		preflight.refusalReason = "pattern did not resolve to a valid rel32 call target";
		RefusePlayerArrayStub(preflight);
		return false;
	}

	uintptr_t isObjectTargetAddress = 0;
	uintptr_t startTargetAddress = 0;
	if (!CheckedAddAddress(isObjectFunction, 45, &isObjectTargetAddress))
	{
		PlayerArrayStubPreflight preflight;
		preflight.definition = &kIsObjectSyncedWithPlayersDefinition;
		preflight.refusalReason = "hook-target address calculation overflows";
		RefusePlayerArrayStub(preflight);
		return false;
	}
	if (!CheckedAddAddress(
			reinterpret_cast<uintptr_t>(startSynchronisingPattern.get(0).get<uint8_t>()),
			9,
			&startTargetAddress))
	{
		PlayerArrayStubPreflight preflight;
		preflight.definition = &kStartSynchronisingDefinition;
		preflight.refusalReason = "hook-target address calculation overflows";
		RefusePlayerArrayStub(preflight);
		return false;
	}
	const uintptr_t dependencyTargetAddress = reinterpret_cast<uintptr_t>(
		dependencyThreadUpdatePattern.get(0).get<uint8_t>());

	uintptr_t isObjectSuccess = 0;
	uintptr_t isObjectFail = 0;
	uintptr_t startSuccess = 0;
	uintptr_t startFail = 0;
	uintptr_t dependencySuccess = 0;
	uintptr_t dependencyFail = 0;
	if (!CheckedAddAddress(isObjectTargetAddress,
			kIsObjectSyncedWithPlayersDefinition.successOffset, &isObjectSuccess) ||
		!CheckedAddAddress(isObjectTargetAddress,
			kIsObjectSyncedWithPlayersDefinition.failOffset, &isObjectFail))
	{
		PlayerArrayStubPreflight preflight;
		preflight.definition = &kIsObjectSyncedWithPlayersDefinition;
		preflight.refusalReason = "success/fail continuation calculation overflows";
		RefusePlayerArrayStub(preflight);
		return false;
	}
	if (!CheckedAddAddress(startTargetAddress,
			kStartSynchronisingDefinition.successOffset, &startSuccess) ||
		!CheckedAddAddress(startTargetAddress,
			kStartSynchronisingDefinition.failOffset, &startFail))
	{
		PlayerArrayStubPreflight preflight;
		preflight.definition = &kStartSynchronisingDefinition;
		preflight.refusalReason = "success/fail continuation calculation overflows";
		RefusePlayerArrayStub(preflight);
		return false;
	}
	if (!CheckedAddAddress(dependencyTargetAddress,
			kDependencyThreadUpdateDefinition.successOffset, &dependencySuccess) ||
		!CheckedAddAddress(dependencyTargetAddress,
			kDependencyThreadUpdateDefinition.failOffset, &dependencyFail))
	{
		PlayerArrayStubPreflight preflight;
		preflight.definition = &kDependencyThreadUpdateDefinition;
		preflight.refusalReason = "success/fail continuation calculation overflows";
		RefusePlayerArrayStub(preflight);
		return false;
	}

	static IsObjectSyncedWithPlayersStub isObjectStub;
	static StartSynchronisingStub startSynchronisingStub;
	static DependencyThreadUpdateStub dependencyThreadUpdateStub;
	isObjectStub.Init(
		reinterpret_cast<uintptr_t>(&GetPlayersRemote),
		reinterpret_cast<uintptr_t>(&GetPlayerCount),
		isObjectSuccess,
		isObjectFail);
	startSynchronisingStub.Init(
		reinterpret_cast<uintptr_t>(&GetPlayersRemote),
		reinterpret_cast<uintptr_t>(&GetPlayerCount),
		startSuccess,
		startFail);
	dependencyThreadUpdateStub.Init(
		reinterpret_cast<uintptr_t>(&GetPlayerByIndex),
		dependencySuccess,
		dependencyFail);

	void* isObjectGeneratedStub = isObjectStub.GetCode();
	void* startGeneratedStub = startSynchronisingStub.GetCode();
	void* dependencyGeneratedStub = dependencyThreadUpdateStub.GetCode();
	void* isObjectRelay = hook::AllocateFunctionStub(
		isObjectGeneratedStub, kIsObjectSyncedWithPlayersDefinition.relayRegister);
	void* startRelay = hook::AllocateFunctionStub(
		startGeneratedStub, kStartSynchronisingDefinition.relayRegister);
	void* dependencyRelay = hook::AllocateFunctionStub(
		dependencyGeneratedStub, kDependencyThreadUpdateDefinition.relayRegister);

	auto isObjectPreflight = PreparePlayerArrayStub(
		kIsObjectSyncedWithPlayersDefinition,
		reinterpret_cast<uint8_t*>(isObjectTargetAddress),
		isObjectRelay,
		isObjectGeneratedStub);
	auto startPreflight = PreparePlayerArrayStub(
		kStartSynchronisingDefinition,
		reinterpret_cast<uint8_t*>(startTargetAddress),
		startRelay,
		startGeneratedStub);
	auto dependencyPreflight = PreparePlayerArrayStub(
		kDependencyThreadUpdateDefinition,
		reinterpret_cast<uint8_t*>(dependencyTargetAddress),
		dependencyRelay,
		dependencyGeneratedStub);
	PlayerArrayStubPreflight* preflights[] = {
		&isObjectPreflight, &startPreflight, &dependencyPreflight
	};
	for (auto preflight : preflights)
	{
		if (preflight->refusalReason)
		{
			RefusePlayerArrayStub(*preflight);
			return false;
		}
	}

#ifdef _DEBUG
	RunPlayerArrayStubNegativeFixture(kIsObjectSyncedWithPlayersDefinition, 12);
	RunPlayerArrayStubNegativeFixture(kStartSynchronisingDefinition, 8);
	RunPlayerArrayStubNegativeFixture(kDependencyThreadUpdateDefinition, 7);
	RunPlayerArrayStubExecutableFixtures();
#endif

	for (const auto preflight : preflights)
	{
		trace("Player-array stub preflight: label=%s targetRva=0x%llx overwritten=%zu "
			"patchSpan=%zu successRva=0x%llx failRva=0x%llx relayRegister=%d result=validated\n",
			preflight->definition->label,
			static_cast<unsigned long long>(preflight->targetRva),
			preflight->definition->overwrittenSize,
			preflight->definition->patchSpan,
			static_cast<unsigned long long>(preflight->successRva),
			static_cast<unsigned long long>(preflight->failRva),
			preflight->definition->relayRegister);
	}

	return ApplyPlayerArrayStubBatch(preflights, std::size(preflights));
}

static void* (*g_getRelevancePlayers)(void*, void*, void*, bool);
static void* _getRelevancePlayers(void* a1, void* a2, void* a3, bool a4)
{
	trace("Return address %p\n", (void*)hook::get_unadjusted(_ReturnAddress()));
	return g_getRelevancePlayers(a1, a2, a3, a4);
}


static HookFunction hookFunction([]
{
	if (!InstallRdrPlayerArrayHelperStubs())
	{
		return;
	}

	// Vehicle scene related
	{
		// Recovered 1491.50 basic block:
		//   cmp sil, 0x20
		//   ... optional diagnostic path ...
		//   movzx eax, sil
		//   mov rsi, [rbp+rax*8+0x180]
		//   mov ecx, [rdi+0xb90]
		//   mov eax, ecx
		//   shr eax, 1
		//
		// The prologue leaves RSP 16-byte aligned here. RBP, RBX, RDI, R14,
		// R15, XMM7 and XMM8 are live nonvolatile state. RAX and RCX are
		// immediately overwritten after the continuation; no volatile GPR,
		// volatile XMM value, or incoming flag is consumed there. The stub
		// still retains the overwritten instructions' exact RAX, RCX and
		// RFLAGS semantics, intentionally replacing only RSI.
		auto pattern = hook::pattern("40 0F B6 C6 48 8B B4 C5");
		const size_t matchCount = pattern.size();
		if (matchCount != 1)
		{
			VehicleSceneHookPreflight preflight;
			preflight.refusalReason =
				matchCount == 0 ? "hook pattern was not found" : "hook pattern is not unique";
			if (matchCount > 0)
			{
				const uintptr_t matchAddress =
					reinterpret_cast<uintptr_t>(pattern.get(0).get<void>());
				MEMORY_BASIC_INFORMATION memoryInfo{};
				if (VirtualQuery(reinterpret_cast<void*>(matchAddress), &memoryInfo, sizeof(memoryInfo)) == sizeof(memoryInfo) &&
					matchAddress >= reinterpret_cast<uintptr_t>(memoryInfo.AllocationBase))
				{
					preflight.targetRva =
						matchAddress - reinterpret_cast<uintptr_t>(memoryInfo.AllocationBase);
				}
			}

			RefuseVehicleSceneHook(preflight);
			return;
		}

		auto location = pattern.get(0).get<uint8_t>();
		VehicleSceneHookPreflight preflight;
		uintptr_t allocationBase = 0;
		constexpr size_t kValidatedRangeSize =
			kVehicleSceneOverwriteSize + std::size(kVehicleSceneContinuationBytes);
		if (!ValidateExecutableRange(location, kValidatedRangeSize, &allocationBase))
		{
			preflight.refusalReason =
				"target and continuation are not in committed executable memory";
		}
		else
		{
			const uintptr_t targetAddress = reinterpret_cast<uintptr_t>(location);
			if (targetAddress < allocationBase)
			{
				preflight.refusalReason = "target address precedes its module allocation base";
			}
			else
			{
				preflight = ValidateVehicleSceneHookBytes(location, kVehicleSceneOverwriteSize);
				preflight.targetRva = targetAddress - allocationBase;
				if (!preflight.refusalReason &&
					memcmp(location + kVehicleSceneOverwriteSize,
						kVehicleSceneContinuationBytes,
						sizeof(kVehicleSceneContinuationBytes)) != 0)
				{
					preflight.refusalReason =
						"continuation is not the expected mov ecx, [rdi+0xb90]";
				}
			}
		}

		if (preflight.refusalReason)
		{
			RefuseVehicleSceneHook(preflight);
			return;
		}

#ifdef _DEBUG
		RunVehicleSceneHookNegativeFixture();
		RunVehicleSceneHookExecutableFixture();
#endif

		const uintptr_t targetAddress = reinterpret_cast<uintptr_t>(location);
		if (targetAddress > std::numeric_limits<uintptr_t>::max() - kVehicleSceneOverwriteSize)
		{
			preflight.refusalReason = "continuation address calculation overflows";
			RefuseVehicleSceneHook(preflight);
			return;
		}

		const uintptr_t continuationAddress = targetAddress + kVehicleSceneOverwriteSize;
		static VehicleScenePlayerLookupStub patchStub;
		patchStub.Init(reinterpret_cast<uintptr_t>(&GetPlayerByIndex), continuationAddress);

		// Relay register 0 is RAX, which movzx immediately defines. The old
		// register-5 relay corrupted live nonvolatile RBP before reaching the JIT.
		void* relay = hook::AllocateFunctionStub(patchStub.GetCode(), 0);
		const uintptr_t relayAddress = reinterpret_cast<uintptr_t>(relay);
		const uintptr_t jumpEnd = targetAddress + 5;
		int64_t jumpDisplacement = 0;
		if (relayAddress >= jumpEnd)
		{
			const uint64_t distance = relayAddress - jumpEnd;
			if (distance > static_cast<uint64_t>(std::numeric_limits<int32_t>::max()))
			{
				preflight.refusalReason = "relay jump displacement does not fit in 32 bits";
			}
			else
			{
				jumpDisplacement = static_cast<int64_t>(distance);
			}
		}
		else
		{
			const uint64_t distance = jumpEnd - relayAddress;
			const uint64_t maximumNegativeDistance =
				static_cast<uint64_t>(std::numeric_limits<int32_t>::max()) + 1;
			if (distance > maximumNegativeDistance)
			{
				preflight.refusalReason = "relay jump displacement does not fit in 32 bits";
			}
			else
			{
				jumpDisplacement = -static_cast<int64_t>(distance);
			}
		}

		if (preflight.refusalReason)
		{
			RefuseVehicleSceneHook(preflight);
			return;
		}

		uint8_t replacement[kVehicleSceneOverwriteSize];
		memset(replacement, 0x90, sizeof(replacement));
		replacement[0] = 0xE9;
		const int32_t relativeJump = static_cast<int32_t>(jumpDisplacement);
		memcpy(replacement + 1, &relativeJump, sizeof(relativeJump));

		// This is the final operation before changing executable memory.
		if (memcmp(location, preflight.originalBytes, sizeof(preflight.originalBytes)) != 0)
		{
			preflight.refusalReason = "overwritten bytes changed after validation";
			RefuseVehicleSceneHook(preflight);
			return;
		}

		bool applicationEntered = false;
		if (!BeginVehicleSceneHookApplication(preflight, &applicationEntered) || !applicationEntered)
		{
			preflight.refusalReason = "validated patch did not enter the application pass";
			RefuseVehicleSceneHook(preflight);
			return;
		}

		trace("Vehicle-scene hook preflight: label=%s targetRva=0x%llx overwritten=%zu "
			"continuationRva=0x%llx result=validated\n",
			kVehicleSceneHookLabel,
			static_cast<unsigned long long>(preflight.targetRva),
			kVehicleSceneOverwriteSize,
			static_cast<unsigned long long>(preflight.targetRva + kVehicleSceneOverwriteSize));

		DWORD oldProtection = 0;
		if (!VirtualProtect(location, sizeof(replacement), PAGE_EXECUTE_READWRITE, &oldProtection))
		{
			preflight.refusalReason = "failed to make the validated hook range writable";
			RefuseVehicleSceneHook(preflight);
			return;
		}

		// A single application write prevents a validation refusal from leaving
		// a NOP-only or jump-only partial installation.
		memcpy(location, replacement, sizeof(replacement));
		const BOOL cacheFlushed =
			FlushInstructionCache(GetCurrentProcess(), location, sizeof(replacement));
		DWORD ignoredProtection = 0;
		const BOOL protectionRestored =
			VirtualProtect(location, sizeof(replacement), oldProtection, &ignoredProtection);
		if (!cacheFlushed || !protectionRestored)
		{
			FatalError("Vehicle-scene hook application failed for %s at module RVA 0x%llx "
				"(instructionCache=%s protectionRestore=%s)",
				kVehicleSceneHookLabel,
				static_cast<unsigned long long>(preflight.targetRva),
				cacheFlushed ? "flushed" : "failed",
				protectionRestored ? "restored" : "failed");
		}
	}

	g_getRelevancePlayers = hook::trampoline(hook::get_pattern("48 8B C4 48 89 58 ? 48 89 68 ? 48 89 70 ? 57 41 54 41 55 41 56 41 57 48 83 EC ? 0F 29 70 ? 41 8A D9"), _getRelevancePlayers);
});
