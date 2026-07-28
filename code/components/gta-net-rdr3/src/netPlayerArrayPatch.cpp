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

static void* (*g_getRelevancePlayers)(void*, void*, void*, bool);
static void* _getRelevancePlayers(void* a1, void* a2, void* a3, bool a4)
{
	trace("Return address %p\n", (void*)hook::get_unadjusted(_ReturnAddress()));
	return g_getRelevancePlayers(a1, a2, a3, a4);
}


static HookFunction hookFunction([]
{
	// Fix netObject::_isObjectSyncedWithPlayers
	{
		auto location = hook::get_call(hook::get_pattern("E8 ? ? ? ? 3A C3 74 ? B3 ? 8A C3 48 83 C4 ? 5B C3 40 53 48 83 EC ? 48 8B 01"));

		/*
		.text:0000000142C0C1F5 48 8B 3D 54 26 F0 02                                         mov     rdi, cs:rage__netInterface__m_PlayerMgr
		.text:0000000142C0C1FC 84 C0                                                        test    al, al
		.text:0000000142C0C1FE 74 08                                                        jz      short loc_142C0C208
		.text:0000000142C0C200 8B AF 9C 02 00 00                                            mov     ebp, [rdi+29Ch]
		.text:0000000142C0C206 EB 02                                                        jmp     short loc_142C0C20A
		*/
		static struct : jitasm::Frontend
		{
			intptr_t retnFail = 0;
			intptr_t retnSuccess = 0;

			void Init(const intptr_t success, const intptr_t fail)
			{
				this->retnSuccess = success;
				this->retnFail = fail;
			}

			virtual void InternalMain() override
			{
				push(rax);
				mov(r11, reinterpret_cast<uintptr_t>(&GetPlayersRemote));
				call(r11);
				mov(rdi, rax);
				pop(rax);

				test(al, al);
				jz("Fail");

				push(rax);
				mov(r11, reinterpret_cast<uintptr_t>(&GetPlayerCount));
				call(r11);
				mov(ebp, eax);
				pop(rax);

				mov(r11, retnSuccess);
				jmp(r11);

				L("Fail");
				mov(r11, retnFail);
				jmp(r11);
			};
		} patchStub;

		const uintptr_t patch = (uintptr_t)location + 45;

		const uintptr_t retnFail = patch + 19;
		const uintptr_t retnSuccess = retnFail + 2;

		patchStub.Init(retnSuccess, retnFail);

		hook::nop(patch, 19);
		hook::nop(retnSuccess + 4, 7);
		hook::jump_reg<5>(patch, patchStub.GetCode());
	}

	// Fix StartSynchronising by using our own playerList
	{
		auto location = hook::get_pattern("8A 15 ? ? ? ? 44 8A F8", 9);
		/*
		.text:0000000142C1D48D 48 8B 1D BC 13 EF 02                                            mov     rbx, cs:rage__netInterface__m_PlayerMgr
		.text:0000000142C1D494 84 D2                                                           test    dl, dl
		.text:0000000142C1D496 74 08                                                           jz      short loc_142C1D4A0
		.text:0000000142C1D498 8B 8B 9C 02 00 00                                               mov     ecx, [rbx+29Ch]
		.text:0000000142C1D49E EB 02                                                           jmp     short loc_142C1D4A2
		.text:0000000142C1D4A0 33 C9                                                           xor     ecx, ecx
		.text:0000000142C1D4A2 84 D2                                                           test    dl, dl
		.text:0000000142C1D4A4 74 09                                                           jz      short loc_142C1D4AF
		.text:0000000142C1D4A6 48 81 C3 98 07 00 00                                            add     rbx, 798h
		*/
		static struct : jitasm::Frontend
		{
			intptr_t retnFail = 0;
			intptr_t retnSuccess = 0;

			void Init(const intptr_t success, const intptr_t fail)
			{
				this->retnSuccess = success;
				this->retnFail = fail;
			}

			virtual void InternalMain() override
			{
				push(rax);
				mov(r11, reinterpret_cast<uintptr_t>(&GetPlayersRemote));
				call(r11);
				mov(rbx, rax);
				pop(rax);

				test(dl, dl);
				jz("Fail");

				push(rax);
				mov(r11, reinterpret_cast<uintptr_t>(&GetPlayerCount));
				call(r11);
				mov(ecx, eax);
				pop(rax);

				mov(r11, retnSuccess);
				jmp(r11);

				L("Fail");
				mov(r11, retnFail);
				jmp(r11);
			};
		} patchStub;

		const uintptr_t retnFail = (uintptr_t)location + 19;
		const uintptr_t retnSuccess = retnFail + 2;

		patchStub.Init(retnSuccess, retnFail);

		hook::nop(location, 19);
		hook::jump_reg<5>(location, patchStub.GetCode());

		// Remove +add
		hook::nop((uintptr_t)location + 0x19, 7);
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

	// Patch netObject::DependencyThreadUpdate
	{
		auto location = hook::get_pattern("0F B6 C3 48 8B B4 C6");

		static struct : jitasm::Frontend
		{
			uintptr_t retnFail;
			uintptr_t retnSuccess;

			void Init(uintptr_t success, uintptr_t fail)
			{
				retnFail = fail;
				retnSuccess = success;
			}

			virtual void InternalMain() override
			{
				// Original code
				movzx(eax, bl);
				push(rcx);

				mov(rcx, rax);
				mov(r11, reinterpret_cast<uintptr_t>(&GetPlayerByIndex));
				call(r11);

				mov(rsi, rax);

				pop(rcx);

				test(rsi, rsi);
				jz("fail");

				mov(r11, retnSuccess);
				jmp(r11);

				L("fail");
				mov(r11, retnFail);
				jmp(r11);
			}
		} patchStub2;

		const uintptr_t retnSuccess = (uintptr_t)location + 16;
		const uintptr_t retnFail = retnSuccess + 50;

		hook::nop(location, 16);
		patchStub2.Init(retnSuccess, retnFail);
		hook::jump_reg<5>(location, patchStub2.GetCode());
	}

	g_getRelevancePlayers = hook::trampoline(hook::get_pattern("48 8B C4 48 89 58 ? 48 89 68 ? 48 89 70 ? 57 41 54 41 55 41 56 41 57 48 83 EC ? 0F 29 70 ? 41 8A D9"), _getRelevancePlayers);
});
