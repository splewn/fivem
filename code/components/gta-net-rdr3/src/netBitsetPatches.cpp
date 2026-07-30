#include <StdInc.h>

#include <Hooking.h>
#include <Hooking.Stubs.h>
#include <Error.h>
#include <MinHook.h>
#include <NetLibrary.h>
#include <netObject.h>
#include <ICoreGameInit.h>
#include <CoreConsole.h>
#include <netPlayerManager.h>
#include <netBitsets.h>
#include <netObjectMgr.h>

#include <array>
#include <limits>
#include <udis86.h>

// RDR3 makes extensive use of 32 sized ints that are used as bitsets with flags being the players physicalIndexes.
// This causes unintended behaviour with >32 indexes as they will try reading/writing past the bounds of the bitset.
// Usually leading to crashes or other problems. As a result, we create an extra set of int32's for indexes >32 to make use of.
// Restoring original functionality

static const uint8_t kOriginalPlayers = 32;
static const uint8_t kMaxPlayers = 128;
static const size_t kMaxObjects = 65536;
static constexpr uint16_t kInvalidObjectId = 0xFFFF;

inline bool IsValidObjectId(uint16_t objectId)
{
	return objectId < 65535;
}

inline bool GetValidObjectId(rage::netObject* object, uint16_t& outObjectId)
{
	if (!object)
	{
		return false;
	}
	outObjectId = object->GetObjectId();
	return IsValidObjectId(outObjectId);
}

extern ICoreGameInit* icgi;

// Extend bitsets to handle more then 32 players at a time
constexpr size_t kBitsSize = 32;
constexpr size_t kBitsetArraySize = kMaxPlayers / kBitsSize;
using PlayerBitset = uint32_t[kMaxPlayers][kBitsetArraySize];
using ObjectBitset = uint32_t[kMaxObjects][kBitsetArraySize];

inline bool GetExtendedPlayerBitsetIndex(uint8_t physicalIndex, uint32_t& outWordIndex, uint32_t& outBitMask)
{
	if (physicalIndex < 32 || physicalIndex >= kMaxPlayers)
	{
		return false;
	}

	outWordIndex = (physicalIndex / kBitsSize) - 1;
	const uint32_t bit = physicalIndex % kBitsSize;
	outBitMask = uint32_t(1) << bit;
	return true;
}

// Word zero mirrors the native membership slot conceptually; the validated
// high-index bridge writes only words one through three.
using RemotePlayerMembershipStorage = std::array<uint32_t, kBitsetArraySize>;
static RemotePlayerMembershipStorage g_remotePlayersInScope{};
static_assert(std::tuple_size_v<RemotePlayerMembershipStorage> == 4);

// Bitsets for Objects
ObjectBitset g_netObjAcknowledgement;
ObjectBitset g_netObjScopeState;
ObjectBitset g_netObjPlayerTargetting;
// Bitsets for Players

rage::atPlayerBitsets g_playerFocusPositionUpdateBitset;
rage::atPlayerBitsets g_physicalPlayers;

void ClearNetObject(rage::netObject* object)
{
	uint16_t objectId = 0;
	if (!GetValidObjectId(object, objectId))
	{
		return;
	}
	memset(g_netObjAcknowledgement[objectId], 0, sizeof(g_netObjAcknowledgement[objectId]));
	memset(g_netObjScopeState[objectId], 0, sizeof(g_netObjScopeState[objectId]));
	memset(g_netObjPlayerTargetting[objectId], 0, sizeof(g_netObjPlayerTargetting[objectId]));
}

// Initialize bitsets to match base game behaviour
void SetupNetObject(rage::netObject* object)
{
	uint16_t objectId = 0;
	if (!GetValidObjectId(object, objectId))
	{
		return;
	}

	// The game sets every bit in the bitflag to 1 for ped targetting.
	for (int i = 0; i < kBitsetArraySize; i++)
	{
		g_netObjPlayerTargetting[objectId][i] = 0xFFFFFFFF;
	}
}

// netObject Player Acknowledgments. In onesync these are only set in rare cases (outside of player 31)
static bool (*g_origNetobjIsPlayerAcknowledged)(rage::netObject*, CNetGamePlayer*);
static bool netObject__IsPlayerAcknowledged(rage::netObject* object, CNetGamePlayer* player)
{
	if (!object || !player)
	{
		return false;
	}

	uint16_t objectId = 0;
	if (!GetValidObjectId(object, objectId))
	{
		return false;
	}

	uint8_t physicalIndex = player->physicalPlayerIndex();
	if (!icgi->OneSyncEnabled || physicalIndex < 32)
	{
		return g_origNetobjIsPlayerAcknowledged ? g_origNetobjIsPlayerAcknowledged(object, player) : false;
	}

	uint32_t wordIndex = 0;
	uint32_t mask = 0;
	if (!GetExtendedPlayerBitsetIndex(physicalIndex, wordIndex, mask))
	{
		return false;
	}

	return (g_netObjAcknowledgement[objectId][wordIndex] & mask) != 0;
}

static uint32_t (*g_origNetObjectSetPlayerAcknowledged)(rage::netObject*, CNetGamePlayer*, bool);
static uint32_t netObject__setPlayerAcknowledged(rage::netObject* object, CNetGamePlayer* player, bool state)
{
	if (!object || !player)
	{
		return 0;
	}

	uint16_t objectId = 0;
	if (!GetValidObjectId(object, objectId))
	{
		return 0;
	}

	uint8_t physicalIndex = player->physicalPlayerIndex();

	// Allow non-onesync and index 31 to behave as intended
	if (!icgi->OneSyncEnabled || physicalIndex < 0x20)
	{
		return g_origNetObjectSetPlayerAcknowledged ? g_origNetObjectSetPlayerAcknowledged(object, player, state) : 0;
	}

	uint32_t wordIndex = 0;
	uint32_t mask = 0;
	if (!GetExtendedPlayerBitsetIndex(physicalIndex, wordIndex, mask))
	{
		return 0;
	}

	if (state)
	{
		g_netObjAcknowledgement[objectId][wordIndex] |= mask;
	}
	else
	{
		g_netObjAcknowledgement[objectId][wordIndex] &= ~mask;
	}

	return g_netObjAcknowledgement[objectId][wordIndex];
}

// netObject Pending removal, we can stub this in onesync
static uint32_t (*g_origSetPendingRemovalByPlayer)(rage::netObject*, CNetGamePlayer*, uint8_t);
static uint32_t netObject__setPendingRemovalByPlayer(rage::netObject* object, CNetGamePlayer* player, uint8_t newState)
{
	if (!object || !player)
	{
		return 0;
	}

	uint16_t objectId = 0;
	if (!GetValidObjectId(object, objectId))
	{
		return 0;
	}

	uint8_t physicalIndex = player->physicalPlayerIndex();
	if (!icgi->OneSyncEnabled || physicalIndex < 0x20)
	{
		return g_origSetPendingRemovalByPlayer ? g_origSetPendingRemovalByPlayer(object, player, newState) : 0;
	}

	return 0;
}

static bool (*g_origIsPendingRemovalByPlayer)(rage::netObject*, CNetGamePlayer*);
static bool netObject__isPendingRemovalByPlayer(rage::netObject* object, CNetGamePlayer* player)
{
	if (!object || !player)
	{
		return false;
	}

	uint16_t objectId = 0;
	if (!GetValidObjectId(object, objectId))
	{
		return false;
	}

	uint8_t physicalIndex = player->physicalPlayerIndex();
	// Allow non-onesync and index 31 to behave as intended
	if (!icgi->OneSyncEnabled || physicalIndex < 0x20)
	{
		return g_origIsPendingRemovalByPlayer ? g_origIsPendingRemovalByPlayer(object, player) : false;
	}

	// Onesync doesn't care about the result
	return false;
}

// netObject player targetting
static bool (*g_origSetCanBeTargetted)(rage::netObject*, uint8_t, bool);
static bool netObject__setCanBeTargetted(rage::netObject* object, uint8_t physicalIndex, bool state)
{
	if (!object)
	{
		return false;
	}

	uint16_t objectId = 0;
	if (!GetValidObjectId(object, objectId))
	{
		return false;
	}

	if (!icgi->OneSyncEnabled || physicalIndex < 0x20)
	{
		return g_origSetCanBeTargetted ? g_origSetCanBeTargetted(object, physicalIndex, state) : false;
	}

	uint32_t wordIndex = 0;
	uint32_t mask = 0;
	if (!GetExtendedPlayerBitsetIndex(physicalIndex, wordIndex, mask))
	{
		return false;
	}

	if (state)
	{
		g_netObjPlayerTargetting[objectId][wordIndex] |= mask;
	}
	else
	{
		g_netObjPlayerTargetting[objectId][wordIndex] &= ~mask;
	}

	return true;
}

static bool (*g_origCanBeTargetted)(rage::netObject*, uint8_t);
static bool netObject__canBeTargetted(rage::netObject* object, uint8_t physicalIndex)
{
	if (!object)
	{
		return false;
	}

	uint16_t objectId = 0;
	if (!GetValidObjectId(object, objectId))
	{
		return false;
	}

	if (!icgi->OneSyncEnabled || physicalIndex < 0x20)
	{
		return g_origCanBeTargetted ? g_origCanBeTargetted(object, physicalIndex) : false;
	}

	uint32_t wordIndex = 0;
	uint32_t mask = 0;
	if (!GetExtendedPlayerBitsetIndex(physicalIndex, wordIndex, mask))
	{
		return false;
	}

	return (g_netObjPlayerTargetting[objectId][wordIndex] & mask) != 0;
}

static uint32_t (*g_netObject__setScopeState)(rage::netObject*, CNetGamePlayer*);
static uint32_t netObject__setScopeState(rage::netObject* object, CNetGamePlayer* player)
{
	if (!object || !player)
	{
		return 0;
	}

	uint16_t objectId = 0;
	if (!GetValidObjectId(object, objectId))
	{
		return 0;
	}

	uint8_t physicalIndex = player->physicalPlayerIndex();
	if (!icgi->OneSyncEnabled || physicalIndex < 0x20)
	{
		if (g_netObject__setScopeState)
		{
			return g_netObject__setScopeState(object, player);
		}
		return 0;
	}

	uint32_t wordIndex = 0;
	uint32_t mask = 0;
	if (!GetExtendedPlayerBitsetIndex(physicalIndex, wordIndex, mask))
	{
		return 0;
	}

	g_netObjScopeState[objectId][wordIndex] |= mask;

	return g_netObjScopeState[objectId][wordIndex];
}

static constexpr char kRemotePlayerBitsetHookLabel[] =
	"rdr3.remote-player-membership-bitset";
static constexpr size_t kRemotePlayerBitsetOverwriteSize = 6;
static constexpr size_t kRemotePlayerBitsetNativeUpdateSize = 24;
static constexpr size_t kRemotePlayerBitsetFollowingInstructionSize = 7;
static constexpr size_t kRemotePlayerBitsetStubSize = 46;
static constexpr size_t kRemotePlayerMembershipStorageStubSize = 55;
static constexpr size_t kRemotePlayerBitsetLowResumeOffset =
	kRemotePlayerBitsetOverwriteSize;
static constexpr size_t kRemotePlayerBitsetHighResumeOffset =
	kRemotePlayerBitsetOverwriteSize + kRemotePlayerBitsetNativeUpdateSize;

static constexpr uint8_t kRemotePlayerBitsetOverwrittenBytes[] = {
	0x0F, 0xB6, 0x4F, 0x19, // movzx ecx, byte ptr [rdi+19h]
	0x8B, 0xD1              // mov edx, ecx
};
static constexpr uint8_t kRemotePlayerBitsetNativeUpdateBytes[] = {
	0x83, 0xE1, 0x1F,                         // and ecx, 1Fh
	0x48, 0xC1, 0xEA, 0x05,                   // shr rdx, 5
	0x8B, 0x84, 0x93, 0x90, 0x08, 0x00, 0x00, // mov eax, [rbx+rdx*4+890h]
	0x0F, 0xAB, 0xC8,                         // bts eax, ecx
	0x89, 0x84, 0x93, 0x90, 0x08, 0x00, 0x00  // mov [rbx+rdx*4+890h], eax
};
static constexpr uint8_t kRemotePlayerBitsetFollowingInstructionBytes[] = {
	0x83, 0xBB, 0x9C, 0x02, 0x00, 0x00, 0x1F // cmp dword ptr [rbx+29Ch], 1Fh
};

struct RemotePlayerBitsetHookPreflight
{
	uint8_t* target = nullptr;
	uint8_t* trampoline = nullptr;
	uint8_t* storageStub = nullptr;
	uint8_t* lowResume = nullptr;
	uint8_t* highResume = nullptr;
	uintptr_t targetRva = std::numeric_limits<uintptr_t>::max();
	uintptr_t lowResumeRva = std::numeric_limits<uintptr_t>::max();
	uintptr_t highResumeRva = std::numeric_limits<uintptr_t>::max();
	const char* refusalReason = nullptr;
	std::array<uint8_t, kRemotePlayerBitsetOverwriteSize> originalBytes{};
	std::array<uint8_t, kRemotePlayerBitsetOverwriteSize> replacementBytes{};
	std::array<uint8_t, kRemotePlayerBitsetStubSize> trampolineBytes{};
	std::array<uint8_t, kRemotePlayerMembershipStorageStubSize> storageStubBytes{};
};

static bool IsRemotePlayerBitsetExecutableProtection(DWORD protection)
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

static bool ValidateRemotePlayerMembershipWritableRange(
	const void* address, size_t size)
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

	MEMORY_BASIC_INFORMATION memoryInfo{};
	if (VirtualQuery(address, &memoryInfo, sizeof(memoryInfo)) !=
		sizeof(memoryInfo) || memoryInfo.State != MEM_COMMIT ||
		(memoryInfo.Protect & (PAGE_GUARD | PAGE_NOACCESS)))
	{
		return false;
	}

	switch (memoryInfo.Protect & 0xFF)
	{
		case PAGE_READWRITE:
		case PAGE_WRITECOPY:
		case PAGE_EXECUTE_READWRITE:
		case PAGE_EXECUTE_WRITECOPY:
			break;
		default:
			return false;
	}

	const uintptr_t regionBase = reinterpret_cast<uintptr_t>(memoryInfo.BaseAddress);
	if (memoryInfo.RegionSize > std::numeric_limits<uintptr_t>::max() - regionBase)
	{
		return false;
	}
	return start + size <= regionBase + memoryInfo.RegionSize;
}
static bool ValidateRemotePlayerBitsetExecutableRange(
	const void* address, size_t size, uintptr_t* allocationBase)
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
		if (VirtualQuery(reinterpret_cast<const void*>(cursor), &memoryInfo,
				sizeof(memoryInfo)) != sizeof(memoryInfo) ||
			memoryInfo.State != MEM_COMMIT ||
			(memoryInfo.Protect & (PAGE_GUARD | PAGE_NOACCESS)) ||
			!IsRemotePlayerBitsetExecutableProtection(memoryInfo.Protect))
		{
			return false;
		}

		const uintptr_t regionBase = reinterpret_cast<uintptr_t>(memoryInfo.BaseAddress);
		if (memoryInfo.RegionSize > std::numeric_limits<uintptr_t>::max() - regionBase)
		{
			return false;
		}

		const uintptr_t regionEnd = regionBase + memoryInfo.RegionSize;
		const uintptr_t regionAllocationBase =
			reinterpret_cast<uintptr_t>(memoryInfo.AllocationBase);
		if (regionEnd <= cursor ||
			(expectedAllocationBase && expectedAllocationBase != regionAllocationBase))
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

static bool CheckedAddRemotePlayerBitsetAddress(
	uintptr_t address, size_t offset, uintptr_t* result)
{
	if (!result || offset > std::numeric_limits<uintptr_t>::max() - address)
	{
		return false;
	}

	*result = address + offset;
	return true;
}

template<size_t Count>
static bool HasRemotePlayerBitsetInstructionBoundaries(
	const uint8_t* code, size_t size, const size_t (&expectedLengths)[Count])
{
	if (!code || size == 0)
	{
		return false;
	}

	ud_t ud;
	ud_init(&ud);
	ud_set_mode(&ud, 64);
	ud_set_pc(&ud, reinterpret_cast<uintptr_t>(code));
	ud_set_input_buffer(&ud, code, size);

	size_t decodedSize = 0;
	for (size_t index = 0; index < Count; ++index)
	{
		if (!ud_disassemble(&ud) || ud_insn_mnemonic(&ud) == UD_Iinvalid ||
			ud_insn_len(&ud) != expectedLengths[index])
		{
			return false;
		}

		decodedSize += ud_insn_len(&ud);
	}

	return decodedSize == size;
}

static const char* ValidateRemotePlayerBitsetHookBytes(
	const uint8_t* bytes, size_t size)
{
	if (!bytes || size < kRemotePlayerBitsetOverwriteSize)
	{
		return "incomplete overwritten instruction pair";
	}
	if (memcmp(bytes, kRemotePlayerBitsetOverwrittenBytes,
			kRemotePlayerBitsetOverwriteSize) != 0)
	{
		return "overwritten movzx/mov instruction bytes do not match";
	}

	static constexpr size_t kInstructionLengths[] = { 4, 2 };
	if (!HasRemotePlayerBitsetInstructionBoundaries(bytes,
			kRemotePlayerBitsetOverwriteSize, kInstructionLengths))
	{
		return "overwritten movzx/mov instruction boundaries are invalid";
	}

	return nullptr;
}

static const char* ValidateRemotePlayerBitsetNativeBlock(
	const uint8_t* bytes, size_t size)
{
	const size_t requiredSize = kRemotePlayerBitsetNativeUpdateSize +
		kRemotePlayerBitsetFollowingInstructionSize;
	if (!bytes || size < requiredSize)
	{
		return "native bitset update and following instruction are incomplete";
	}
	if (memcmp(bytes, kRemotePlayerBitsetNativeUpdateBytes,
			kRemotePlayerBitsetNativeUpdateSize) != 0)
	{
		return "native 32-bit bitset update bytes do not match";
	}
	if (memcmp(bytes + kRemotePlayerBitsetNativeUpdateSize,
			kRemotePlayerBitsetFollowingInstructionBytes,
			kRemotePlayerBitsetFollowingInstructionSize) != 0)
	{
		return "instruction following the native bitset update does not match";
	}

	static constexpr size_t kNativeInstructionLengths[] = { 3, 4, 7, 3, 7 };
	if (!HasRemotePlayerBitsetInstructionBoundaries(bytes,
			kRemotePlayerBitsetNativeUpdateSize, kNativeInstructionLengths))
	{
		return "native bitset update instruction boundaries are invalid";
	}
	static constexpr size_t kFollowingInstructionLengths[] = { 7 };
	if (!HasRemotePlayerBitsetInstructionBoundaries(
			bytes + kRemotePlayerBitsetNativeUpdateSize,
			kRemotePlayerBitsetFollowingInstructionSize,
			kFollowingInstructionLengths))
	{
		return "high-index resume target is not an instruction boundary";
	}

	return nullptr;
}

static std::array<uint8_t, kRemotePlayerMembershipStorageStubSize>
BuildRemotePlayerMembershipStorageStub(uintptr_t storageAddress,
	uintptr_t continuationAddress)
{
	std::array<uint8_t, kRemotePlayerMembershipStorageStubSize> code = {
		0x9C,                               // pushfq
		0x50,                               // push rax
		0x51,                               // push rcx
		0x52,                               // push rdx
		0x81, 0xFA, 0x80, 0x00, 0x00, 0x00, // cmp edx, 128
		0x73, 0x17,                         // jae skipUpdate
		0x8B, 0xC2,                         // mov eax, edx
		0xC1, 0xE8, 0x05,                   // shr eax, 5
		0x83, 0xE2, 0x1F,                   // and edx, 1Fh
		0x48, 0xB9, 0, 0, 0, 0, 0, 0, 0, 0, // mov rcx, storageAddress
		0xF0, 0x0F, 0xAB, 0x14, 0x81,       // lock bts [rcx+rax*4], edx
		0x5A,                               // skipUpdate: pop rdx
		0x59,                               // pop rcx
		0x58,                               // pop rax
		0x9D,                               // popfq
		0x50,                               // push rax
		0x48, 0xB8, 0, 0, 0, 0, 0, 0, 0, 0, // mov rax, continuationAddress
		0x48, 0x87, 0x04, 0x24,             // xchg qword ptr [rsp], rax
		0xC3                                // ret
	};
	memcpy(code.data() + 22, &storageAddress, sizeof(storageAddress));
	memcpy(code.data() + 42, &continuationAddress,
		sizeof(continuationAddress));
	return code;
}

static const char* ValidateRemotePlayerMembershipStorageStub(
	const std::array<uint8_t, kRemotePlayerMembershipStorageStubSize>& code,
	uintptr_t storageAddress, uintptr_t continuationAddress)
{
	if (!storageAddress || storageAddress % alignof(uint32_t) != 0)
	{
		return "membership storage address is null or misaligned";
	}
	if (!continuationAddress)
	{
		return "membership storage continuation address is null";
	}

	static constexpr uint8_t kPrefixBytes[] = {
		0x9C, 0x50, 0x51, 0x52,
		0x81, 0xFA, 0x80, 0x00, 0x00, 0x00,
		0x73, 0x17, 0x8B, 0xC2, 0xC1, 0xE8, 0x05,
		0x83, 0xE2, 0x1F, 0x48, 0xB9
	};
	static constexpr uint8_t kControlBytes[] = {
		0xF0, 0x0F, 0xAB, 0x14, 0x81,
		0x5A, 0x59, 0x58, 0x9D, 0x50, 0x48, 0xB8
	};
	static constexpr uint8_t kSuffixBytes[] = {
		0x48, 0x87, 0x04, 0x24, 0xC3
	};
	if (memcmp(code.data(), kPrefixBytes, sizeof(kPrefixBytes)) != 0 ||
		memcmp(code.data() + 30, kControlBytes, sizeof(kControlBytes)) != 0 ||
		memcmp(code.data() + 50, kSuffixBytes, sizeof(kSuffixBytes)) != 0)
	{
		return "membership storage stub control-flow bytes do not match";
	}

	uintptr_t embeddedStorage = 0;
	uintptr_t embeddedContinuation = 0;
	memcpy(&embeddedStorage, code.data() + 22, sizeof(embeddedStorage));
	memcpy(&embeddedContinuation, code.data() + 42,
		sizeof(embeddedContinuation));
	if (embeddedStorage != storageAddress ||
		embeddedContinuation != continuationAddress)
	{
		return "membership storage address or continuation was truncated";
	}

	static constexpr size_t kInstructionLengths[] = {
		1, 1, 1, 1, 6, 2, 2, 3, 3, 10, 5, 1, 1, 1, 1, 1, 10, 4, 1
	};
	if (!HasRemotePlayerBitsetInstructionBoundaries(code.data(), code.size(),
			kInstructionLengths))
	{
		return "membership storage stub instruction boundaries are invalid";
	}
	return nullptr;
}
static std::array<uint8_t, kRemotePlayerBitsetStubSize>
BuildRemotePlayerBitsetTrampoline(uintptr_t lowResume, uintptr_t highResume)
{
	std::array<uint8_t, kRemotePlayerBitsetStubSize> code = {
		0x0F, 0xB6, 0x4F, 0x19,       // movzx ecx, byte ptr [rdi+19h]
		0x8B, 0xD1,                   // mov edx, ecx
		0x9C,                         // pushfq
		0x83, 0xFA, kOriginalPlayers, // cmp edx, 32
		0x73, 0x11,                   // jae highIndex
		0x9D,                         // popfq
		0x50,                         // push rax
		0x48, 0xB8, 0, 0, 0, 0, 0, 0, 0, 0, // mov rax, lowResume
		0x48, 0x87, 0x04, 0x24,       // xchg qword ptr [rsp], rax
		0xC3,                         // ret
		0x9D,                         // highIndex: popfq
		0x50,                         // push rax
		0x48, 0xB8, 0, 0, 0, 0, 0, 0, 0, 0, // mov rax, highResume
		0x48, 0x87, 0x04, 0x24,       // xchg qword ptr [rsp], rax
		0xC3                          // ret
	};
	memcpy(code.data() + 16, &lowResume, sizeof(lowResume));
	memcpy(code.data() + 33, &highResume, sizeof(highResume));
	return code;
}

static const char* ValidateRemotePlayerBitsetTrampoline(
	const std::array<uint8_t, kRemotePlayerBitsetStubSize>& code,
	uintptr_t lowResume, uintptr_t highResume)
{
	if (memcmp(code.data(), kRemotePlayerBitsetOverwrittenBytes,
			kRemotePlayerBitsetOverwriteSize) != 0)
	{
		return "trampoline does not replay the exact movzx/mov instruction pair";
	}
	static constexpr uint8_t kControlBytes[] = {
		0x9C, 0x83, 0xFA, 0x20, 0x73, 0x11, 0x9D, 0x50, 0x48, 0xB8
	};
	if (memcmp(code.data() + 6, kControlBytes, sizeof(kControlBytes)) != 0 ||
		code[24] != 0x48 || code[25] != 0x87 || code[26] != 0x04 ||
		code[27] != 0x24 || code[28] != 0xC3 ||
		code[29] != 0x9D || code[30] != 0x50 || code[31] != 0x48 ||
		code[32] != 0xB8 || code[41] != 0x48 || code[42] != 0x87 ||
		code[43] != 0x04 || code[44] != 0x24 || code[45] != 0xC3)
	{
		return "trampoline control-flow bytes do not match the validated shape";
	}

	uintptr_t embeddedLowResume = 0;
	uintptr_t embeddedHighResume = 0;
	memcpy(&embeddedLowResume, code.data() + 16, sizeof(embeddedLowResume));
	memcpy(&embeddedHighResume, code.data() + 33, sizeof(embeddedHighResume));
	if (embeddedLowResume != lowResume || embeddedHighResume != highResume)
	{
		return "trampoline continuation target was truncated or changed";
	}

	static constexpr size_t kInstructionLengths[] = {
		4, 2, 1, 3, 2, 1, 1, 10, 4, 1, 1, 1, 10, 4, 1
	};
	if (!HasRemotePlayerBitsetInstructionBoundaries(code.data(), code.size(),
			kInstructionLengths))
	{
		return "generated trampoline instruction boundaries are invalid";
	}

	return nullptr;
}

static bool EncodeRemotePlayerBitsetRelativeJump(
	uintptr_t source, uintptr_t destination, int32_t* encodedDisplacement)
{
	uintptr_t jumpEnd = 0;
	if (!encodedDisplacement ||
		!CheckedAddRemotePlayerBitsetAddress(source, 5, &jumpEnd))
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
		const uint64_t maximumNegative =
			static_cast<uint64_t>(std::numeric_limits<int32_t>::max()) + 1;
		if (distance > maximumNegative)
		{
			return false;
		}
		displacement = -static_cast<int64_t>(distance);
	}

	*encodedDisplacement = static_cast<int32_t>(displacement);
	return true;
}

static bool BeginRemotePlayerBitsetHookApplication(
	const RemotePlayerBitsetHookPreflight& preflight, bool* applicationEntered)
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

static void RefuseRemotePlayerBitsetHook(
	const RemotePlayerBitsetHookPreflight& preflight)
{
	const char* reason = preflight.refusalReason ? preflight.refusalReason :
		"unspecified refusal";
	if (preflight.targetRva != std::numeric_limits<uintptr_t>::max())
	{
		trace("Remote-player bitset hook preflight: label=%s targetRva=0x%llx "
			"result=REFUSED reason=%s\n", kRemotePlayerBitsetHookLabel,
			static_cast<unsigned long long>(preflight.targetRva), reason);
		FatalError("Remote-player bitset hook preflight refused for %s at module RVA "
			"0x%llx: %s", kRemotePlayerBitsetHookLabel,
			static_cast<unsigned long long>(preflight.targetRva), reason);
	}
	else
	{
		trace("Remote-player bitset hook preflight: label=%s targetRva=unavailable "
			"result=REFUSED reason=%s\n", kRemotePlayerBitsetHookLabel, reason);
		FatalError("Remote-player bitset hook preflight refused for %s at module RVA "
			"unavailable: %s", kRemotePlayerBitsetHookLabel, reason);
	}
}

static RemotePlayerBitsetHookPreflight PrepareRemotePlayerBitsetHook(
	uint8_t* target, uint8_t* trampoline, uint8_t* storageStub)
{
	RemotePlayerBitsetHookPreflight preflight;
	preflight.target = target;
	preflight.trampoline = trampoline;
	preflight.storageStub = storageStub;
	if (!target || !trampoline || !storageStub)
	{
		preflight.refusalReason =
			"hook target, trampoline, or storage stub allocation is null";
		return preflight;
	}

	const uintptr_t targetAddress = reinterpret_cast<uintptr_t>(target);
	const uintptr_t trampolineAddress = reinterpret_cast<uintptr_t>(trampoline);
	const uintptr_t storageStubAddress = reinterpret_cast<uintptr_t>(storageStub);
	const uintptr_t storageAddress = reinterpret_cast<uintptr_t>(
		g_remotePlayersInScope.data());
	uintptr_t lowResumeAddress = 0;
	uintptr_t highResumeAddress = 0;
	if (!CheckedAddRemotePlayerBitsetAddress(targetAddress,
			kRemotePlayerBitsetLowResumeOffset, &lowResumeAddress) ||
		!CheckedAddRemotePlayerBitsetAddress(targetAddress,
			kRemotePlayerBitsetHighResumeOffset, &highResumeAddress))
	{
		preflight.refusalReason = "continuation address calculation overflows";
		return preflight;
	}
	preflight.lowResume = reinterpret_cast<uint8_t*>(lowResumeAddress);
	preflight.highResume = reinterpret_cast<uint8_t*>(highResumeAddress);

	const size_t validatedTargetSize = kRemotePlayerBitsetHighResumeOffset +
		kRemotePlayerBitsetFollowingInstructionSize;
	uintptr_t targetAllocationBase = 0;
	if (!ValidateRemotePlayerBitsetExecutableRange(target, validatedTargetSize,
			&targetAllocationBase))
	{
		preflight.refusalReason =
			"target, native update, and resume instructions are not executable";
		return preflight;
	}
	const uintptr_t mainModuleBase =
		reinterpret_cast<uintptr_t>(GetModuleHandle(nullptr));
	if (!mainModuleBase || targetAllocationBase != mainModuleBase ||
		targetAddress < mainModuleBase)
	{
		preflight.refusalReason = "hook target is not in the main executable module";
		return preflight;
	}
	preflight.targetRva = targetAddress - mainModuleBase;
	preflight.lowResumeRva = lowResumeAddress - mainModuleBase;
	preflight.highResumeRva = highResumeAddress - mainModuleBase;

	preflight.refusalReason = ValidateRemotePlayerBitsetHookBytes(
		target, kRemotePlayerBitsetOverwriteSize);
	if (preflight.refusalReason)
	{
		return preflight;
	}
	preflight.refusalReason = ValidateRemotePlayerBitsetNativeBlock(
		preflight.lowResume, kRemotePlayerBitsetNativeUpdateSize +
			kRemotePlayerBitsetFollowingInstructionSize);
	if (preflight.refusalReason)
	{
		return preflight;
	}

	uintptr_t lowAllocationBase = 0;
	uintptr_t highAllocationBase = 0;
	if (!ValidateRemotePlayerBitsetExecutableRange(preflight.lowResume, 1,
			&lowAllocationBase) ||
		!ValidateRemotePlayerBitsetExecutableRange(preflight.highResume,
			kRemotePlayerBitsetFollowingInstructionSize, &highAllocationBase) ||
		lowAllocationBase != mainModuleBase || highAllocationBase != mainModuleBase)
	{
		preflight.refusalReason =
			"resume target is not executable memory in the target module";
		return preflight;
	}

	if (!ValidateRemotePlayerBitsetExecutableRange(trampoline,
			kRemotePlayerBitsetStubSize, nullptr) ||
		!ValidateRemotePlayerBitsetExecutableRange(storageStub,
			kRemotePlayerMembershipStorageStubSize, nullptr))
	{
		preflight.refusalReason =
			"trampoline or storage stub destination is not executable memory";
		return preflight;
	}
	if (!ValidateRemotePlayerMembershipWritableRange(
			g_remotePlayersInScope.data(), sizeof(g_remotePlayersInScope)))
	{
		preflight.refusalReason = "membership storage is not writable";
		return preflight;
	}

	uintptr_t targetEnd = 0;
	uintptr_t trampolineEnd = 0;
	uintptr_t storageStubEnd = 0;
	if (!CheckedAddRemotePlayerBitsetAddress(targetAddress,
			kRemotePlayerBitsetOverwriteSize, &targetEnd) ||
		!CheckedAddRemotePlayerBitsetAddress(trampolineAddress,
			kRemotePlayerBitsetStubSize, &trampolineEnd) ||
		!CheckedAddRemotePlayerBitsetAddress(storageStubAddress,
			kRemotePlayerMembershipStorageStubSize, &storageStubEnd) ||
		(targetAddress < trampolineEnd && trampolineAddress < targetEnd) ||
		(targetAddress < storageStubEnd && storageStubAddress < targetEnd) ||
		(trampolineAddress < storageStubEnd &&
			storageStubAddress < trampolineEnd))
	{
		preflight.refusalReason =
			"target, trampoline, and storage stub ranges overlap or overflow";
		return preflight;
	}

	preflight.storageStubBytes = BuildRemotePlayerMembershipStorageStub(
		storageAddress, highResumeAddress);
	preflight.refusalReason = ValidateRemotePlayerMembershipStorageStub(
		preflight.storageStubBytes, storageAddress, highResumeAddress);
	if (preflight.refusalReason)
	{
		return preflight;
	}

	preflight.trampolineBytes = BuildRemotePlayerBitsetTrampoline(
		lowResumeAddress, storageStubAddress);
	preflight.refusalReason = ValidateRemotePlayerBitsetTrampoline(
		preflight.trampolineBytes, lowResumeAddress, storageStubAddress);
	if (preflight.refusalReason)
	{
		return preflight;
	}

	int32_t relativeJump = 0;
	if (!EncodeRemotePlayerBitsetRelativeJump(targetAddress, trampolineAddress,
			&relativeJump))
	{
		preflight.refusalReason = "target-to-trampoline jump does not fit in rel32";
		return preflight;
	}

	memcpy(preflight.originalBytes.data(), target,
		kRemotePlayerBitsetOverwriteSize);
	preflight.replacementBytes.fill(0x90);
	preflight.replacementBytes[0] = 0xE9;
	memcpy(preflight.replacementBytes.data() + 1, &relativeJump,
		sizeof(relativeJump));
	return preflight;
}

static bool ApplyRemotePlayerBitsetHook(RemotePlayerBitsetHookPreflight& preflight)
{
	if (preflight.refusalReason || !preflight.target || !preflight.trampoline ||
		!preflight.storageStub)
	{
		preflight.refusalReason = preflight.refusalReason ? preflight.refusalReason :
			"validated hook state is incomplete";
		RefuseRemotePlayerBitsetHook(preflight);
		return false;
	}

	// Revalidate every instruction byte before the first executable-memory write.
	if (memcmp(preflight.target, preflight.originalBytes.data(),
			preflight.originalBytes.size()) != 0 ||
		ValidateRemotePlayerBitsetHookBytes(preflight.target,
			kRemotePlayerBitsetOverwriteSize) ||
		ValidateRemotePlayerBitsetNativeBlock(preflight.lowResume,
			kRemotePlayerBitsetNativeUpdateSize +
			kRemotePlayerBitsetFollowingInstructionSize) ||
		!ValidateRemotePlayerBitsetExecutableRange(preflight.storageStub,
			kRemotePlayerMembershipStorageStubSize, nullptr) ||
		!ValidateRemotePlayerMembershipWritableRange(
			g_remotePlayersInScope.data(), sizeof(g_remotePlayersInScope)) ||
		ValidateRemotePlayerMembershipStorageStub(preflight.storageStubBytes,
			reinterpret_cast<uintptr_t>(g_remotePlayersInScope.data()),
			reinterpret_cast<uintptr_t>(preflight.highResume)))
	{
		preflight.refusalReason = "validated instruction bytes or storage state changed before application";
		RefuseRemotePlayerBitsetHook(preflight);
		return false;
	}

	bool applicationEntered = false;
	if (!BeginRemotePlayerBitsetHookApplication(preflight, &applicationEntered) ||
		!applicationEntered)
	{
		preflight.refusalReason = "validated hook did not enter the application pass";
		RefuseRemotePlayerBitsetHook(preflight);
		return false;
	}

	trace("Remote-player bitset hook preflight: label=%s targetRva=0x%llx "
		"lowResumeRva=0x%llx highResumeRva=0x%llx overwritten=%zu "
		"trampoline=%zu storageWords=%zu storageStub=%zu result=PASS\n",
		kRemotePlayerBitsetHookLabel,
		static_cast<unsigned long long>(preflight.targetRva),
		static_cast<unsigned long long>(preflight.lowResumeRva),
		static_cast<unsigned long long>(preflight.highResumeRva),
		kRemotePlayerBitsetOverwriteSize, kRemotePlayerBitsetStubSize,
		g_remotePlayersInScope.size(), kRemotePlayerMembershipStorageStubSize);

	// Populate both inert stubs before the target can transfer control to either.
	DWORD oldStorageStubProtection = 0;
	if (!VirtualProtect(preflight.storageStub, preflight.storageStubBytes.size(),
			PAGE_EXECUTE_READWRITE, &oldStorageStubProtection))
	{
		FatalError("Remote-player bitset hook application failed for %s at module "
			"RVA 0x%llx: storage stub protection change failed",
			kRemotePlayerBitsetHookLabel,
			static_cast<unsigned long long>(preflight.targetRva));
		return false;
	}
	memcpy(preflight.storageStub, preflight.storageStubBytes.data(),
		preflight.storageStubBytes.size());
	const BOOL storageStubCacheFlushed = FlushInstructionCache(GetCurrentProcess(),
		preflight.storageStub, preflight.storageStubBytes.size());
	DWORD ignoredProtection = 0;
	const BOOL storageStubProtectionRestored = VirtualProtect(preflight.storageStub,
		preflight.storageStubBytes.size(), oldStorageStubProtection,
		&ignoredProtection);
	const bool storageStubVerified = memcmp(preflight.storageStub,
		preflight.storageStubBytes.data(), preflight.storageStubBytes.size()) == 0;
	if (!storageStubCacheFlushed || !storageStubProtectionRestored ||
		!storageStubVerified)
	{
		FatalError("Remote-player bitset hook application failed for %s at module "
			"RVA 0x%llx (storageStubCache=%s storageStubProtection=%s "
			"storageStubBytes=%s)", kRemotePlayerBitsetHookLabel,
			static_cast<unsigned long long>(preflight.targetRva),
			storageStubCacheFlushed ? "flushed" : "failed",
			storageStubProtectionRestored ? "restored" : "failed",
			storageStubVerified ? "verified" : "mismatch");
		return false;
	}
	// Populate the inert trampoline next. The target cannot execute it until the
	// final six-byte patch is applied.
	DWORD oldTrampolineProtection = 0;
	if (!VirtualProtect(preflight.trampoline, preflight.trampolineBytes.size(),
			PAGE_EXECUTE_READWRITE, &oldTrampolineProtection))
	{
		FatalError("Remote-player bitset hook application failed for %s at module "
			"RVA 0x%llx: trampoline protection change failed",
			kRemotePlayerBitsetHookLabel,
			static_cast<unsigned long long>(preflight.targetRva));
		return false;
	}
	memcpy(preflight.trampoline, preflight.trampolineBytes.data(),
		preflight.trampolineBytes.size());
	const BOOL trampolineCacheFlushed = FlushInstructionCache(GetCurrentProcess(),
		preflight.trampoline, preflight.trampolineBytes.size());
	ignoredProtection = 0;
	const BOOL trampolineProtectionRestored = VirtualProtect(preflight.trampoline,
		preflight.trampolineBytes.size(), oldTrampolineProtection, &ignoredProtection);
	const bool trampolineVerified = memcmp(preflight.trampoline,
		preflight.trampolineBytes.data(), preflight.trampolineBytes.size()) == 0;
	if (!trampolineCacheFlushed || !trampolineProtectionRestored ||
		!trampolineVerified)
	{
		FatalError("Remote-player bitset hook application failed for %s at module "
			"RVA 0x%llx (trampolineCache=%s trampolineProtection=%s "
			"trampolineBytes=%s)", kRemotePlayerBitsetHookLabel,
			static_cast<unsigned long long>(preflight.targetRva),
			trampolineCacheFlushed ? "flushed" : "failed",
			trampolineProtectionRestored ? "restored" : "failed",
			trampolineVerified ? "verified" : "mismatch");
		return false;
	}

	// This is the immediate original-byte check before the target becomes writable.
	if (memcmp(preflight.target, preflight.originalBytes.data(),
			preflight.originalBytes.size()) != 0)
	{
		preflight.refusalReason =
			"overwritten instruction bytes changed immediately before target write";
		RefuseRemotePlayerBitsetHook(preflight);
		return false;
	}

	DWORD oldTargetProtection = 0;
	if (!VirtualProtect(preflight.target, preflight.replacementBytes.size(),
			PAGE_EXECUTE_READWRITE, &oldTargetProtection))
	{
		FatalError("Remote-player bitset hook application failed for %s at module "
			"RVA 0x%llx: target protection change failed",
			kRemotePlayerBitsetHookLabel,
			static_cast<unsigned long long>(preflight.targetRva));
		return false;
	}
	memcpy(preflight.target, preflight.replacementBytes.data(),
		preflight.replacementBytes.size());
	const BOOL targetCacheFlushed = FlushInstructionCache(GetCurrentProcess(),
		preflight.target, preflight.replacementBytes.size());
	ignoredProtection = 0;
	const BOOL targetProtectionRestored = VirtualProtect(preflight.target,
		preflight.replacementBytes.size(), oldTargetProtection, &ignoredProtection);
	const bool targetVerified = memcmp(preflight.target,
		preflight.replacementBytes.data(), preflight.replacementBytes.size()) == 0;
	if (!targetCacheFlushed || !targetProtectionRestored || !targetVerified)
	{
		FatalError("Remote-player bitset hook application failed for %s at module "
			"RVA 0x%llx (targetCache=%s targetProtection=%s targetBytes=%s)",
			kRemotePlayerBitsetHookLabel,
			static_cast<unsigned long long>(preflight.targetRva),
			targetCacheFlushed ? "flushed" : "failed",
			targetProtectionRestored ? "restored" : "failed",
			targetVerified ? "verified" : "mismatch");
		return false;
	}

	trace("Remote-player bitset hook installed: label=%s targetRva=0x%llx "
		"lowResumeRva=0x%llx highResumeRva=0x%llx result=PASS\n",
		kRemotePlayerBitsetHookLabel,
		static_cast<unsigned long long>(preflight.targetRva),
		static_cast<unsigned long long>(preflight.lowResumeRva),
		static_cast<unsigned long long>(preflight.highResumeRva));
	return true;
}

#ifdef _DEBUG
struct RemotePlayerBitsetFixtureResult
{
	uintptr_t expectedRsp = 0;
	uintptr_t observedRsp = 0;
	uintptr_t expectedReturnAddress = 0;
	uintptr_t observedReturnAddress = 0;
	uint64_t expectedFlags = 0;
	uint64_t observedFlags = 0;
	uint64_t observedRax = 0;
	uint64_t observedRcx = 0;
	uint64_t observedRdx = 0;
	uint64_t observedRbx = 0;
	uint64_t observedRbp = 0;
	uint64_t observedRsi = 0;
	uint64_t observedRdi = 0;
	uint64_t observedR8 = 0;
	uint64_t observedR9 = 0;
	uint64_t observedR10 = 0;
	uint64_t observedR11 = 0;
	uint64_t observedR12 = 0;
	uint64_t observedR13 = 0;
	uint64_t observedR14 = 0;
	uint64_t observedR15 = 0;
	uint64_t stackGuardLow = 0;
	uint64_t homeSpace[4]{};
	uint64_t stackGuardHigh = 0;
	uint8_t observedXmm6[16]{};
	uint8_t observedXmm7[16]{};
	uint8_t branch = 0;
};

static constexpr uint8_t kRemotePlayerBitsetFixtureLowBranch = 1;
static constexpr uint8_t kRemotePlayerBitsetFixtureHighBranch = 2;
static constexpr size_t kRemotePlayerBitsetFixtureFrameSize = 0xB8;
static constexpr size_t kRemotePlayerBitsetFixtureHookRspOffset = 0x80;
static constexpr uint64_t kRemotePlayerBitsetFixtureRax = 0x0102030405060708;
static constexpr uint64_t kRemotePlayerBitsetFixtureRbp = 0x2122232425262728;
static constexpr uint64_t kRemotePlayerBitsetFixtureRsi = 0x3132333435363738;
static constexpr uint64_t kRemotePlayerBitsetFixtureR8 = 0x8182838485868788;
static constexpr uint64_t kRemotePlayerBitsetFixtureR9 = 0x9192939495969798;
static constexpr uint64_t kRemotePlayerBitsetFixtureR10 = 0xA1A2A3A4A5A6A7A8;
static constexpr uint64_t kRemotePlayerBitsetFixtureR11 = 0xB1B2B3B4B5B6B7B8;
static constexpr uint64_t kRemotePlayerBitsetFixtureR12 = 0xC1C2C3C4C5C6C7C8;
static constexpr uint64_t kRemotePlayerBitsetFixtureR13 = 0xD1D2D3D4D5D6D7D8;
static constexpr uint64_t kRemotePlayerBitsetFixtureR14 = 0xE1E2E3E4E5E6E7E8;
static constexpr uint64_t kRemotePlayerBitsetFixtureR15 = 0xF1F2F3F4F5F6F7F8;
static constexpr uint64_t kRemotePlayerBitsetFixtureStackGuardLow =
	0x55AA010203040506;
static constexpr uint64_t kRemotePlayerBitsetFixtureStackGuardHigh =
	0xAA55060504030201;
static constexpr uint64_t kRemotePlayerBitsetFixtureHomeSpace[] = {
	0x1112131415161718, 0x2122232425262728,
	0x3132333435363738, 0x4142434445464748
};
static constexpr uint8_t kRemotePlayerBitsetFixtureXmm6[] = {
	0x06, 0x16, 0x26, 0x36, 0x46, 0x56, 0x66, 0x76,
	0x86, 0x96, 0xA6, 0xB6, 0xC6, 0xD6, 0xE6, 0xF6
};
static constexpr uint8_t kRemotePlayerBitsetFixtureXmm7[] = {
	0x07, 0x17, 0x27, 0x37, 0x47, 0x57, 0x67, 0x77,
	0x87, 0x97, 0xA7, 0xB7, 0xC7, 0xD7, 0xE7, 0xF7
};

static RemotePlayerBitsetFixtureResult g_remotePlayerBitsetFixtureResult;

struct RemotePlayerBitsetFixtureEntry : jitasm::Frontend
{
	uintptr_t targetAddress = 0;

	void Init(uintptr_t target)
	{
		targetAddress = target;
	}

	virtual void InternalMain() override
	{
		// Signature: void(uint8_t index, uint8_t* player, uint8_t* manager).
		push(rbx);
		push(rbp);
		push(rsi);
		push(rdi);
		push(r12);
		push(r13);
		push(r14);
		push(r15);
		mov(r12, rcx);
		mov(r13, rdx);
		mov(r14, r8);
		sub(rsp, kRemotePlayerBitsetFixtureFrameSize);
		movdqu(xmmword_ptr[rsp + 0x00], xmm6);
		movdqu(xmmword_ptr[rsp + 0x10], xmm7);
		add(rsp, kRemotePlayerBitsetFixtureHookRspOffset);

		mov(r10, kRemotePlayerBitsetFixtureStackGuardLow);
		mov(qword_ptr[rsp + 0x00], r10);
		for (size_t index = 0; index < std::size(kRemotePlayerBitsetFixtureHomeSpace);
			++index)
		{
			mov(r10, kRemotePlayerBitsetFixtureHomeSpace[index]);
			mov(qword_ptr[rsp + 0x08 + (index * 8)], r10);
		}
		mov(r10, kRemotePlayerBitsetFixtureStackGuardHigh);
		mov(qword_ptr[rsp + 0x28], r10);

		mov(r10, reinterpret_cast<uintptr_t>(kRemotePlayerBitsetFixtureXmm6));
		movdqu(xmm6, xmmword_ptr[r10]);
		mov(r10, reinterpret_cast<uintptr_t>(kRemotePlayerBitsetFixtureXmm7));
		movdqu(xmm7, xmmword_ptr[r10]);
		mov(r10, reinterpret_cast<uintptr_t>(&g_remotePlayerBitsetFixtureResult));
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, expectedRsp)], rsp);
		mov(r11, qword_ptr[rsp + 0x78]);
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult,
			expectedReturnAddress)], r11);

		mov(rax, kRemotePlayerBitsetFixtureRax);
		mov(rbx, r14);
		mov(rcx, 0x1111111111111111);
		mov(rdx, 0x2222222222222222);
		mov(rbp, kRemotePlayerBitsetFixtureRbp);
		mov(rsi, kRemotePlayerBitsetFixtureRsi);
		mov(rdi, r13);
		mov(r8, kRemotePlayerBitsetFixtureR8);
		mov(r9, kRemotePlayerBitsetFixtureR9);
		mov(r12, kRemotePlayerBitsetFixtureR12);
		mov(r13, kRemotePlayerBitsetFixtureR13);
		mov(r14, kRemotePlayerBitsetFixtureR14);
		mov(r15, kRemotePlayerBitsetFixtureR15);
		cld();
		test(al, al);
		pushfq();
		pop(r10);
		mov(r11, reinterpret_cast<uintptr_t>(&g_remotePlayerBitsetFixtureResult));
		mov(qword_ptr[r11 + offsetof(RemotePlayerBitsetFixtureResult, expectedFlags)], r10);
		mov(r10, kRemotePlayerBitsetFixtureR10);
		mov(r11, kRemotePlayerBitsetFixtureR11);

		// Preserve every live register and RFLAGS while transferring without a call.
		push(rax);
		mov(rax, targetAddress);
		xchg(qword_ptr[rsp], rax);
		ret();
	}
};

struct RemotePlayerBitsetFixtureContinuation : jitasm::Frontend
{
	uint8_t branch = 0;

	void Init(uint8_t selectedBranch)
	{
		branch = selectedBranch;
	}

	virtual void InternalMain() override
	{
		// Preserve volatile inputs before using scratch registers to record state.
		pushfq();
		push(rax);
		push(rcx);
		push(rdx);
		push(r8);
		push(r9);
		push(r10);
		push(r11);

		mov(r10, reinterpret_cast<uintptr_t>(&g_remotePlayerBitsetFixtureResult));
		lea(r11, qword_ptr[rsp + 0x40]);
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, observedRsp)], r11);
		mov(r11, qword_ptr[rsp + 0xB8]);
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult,
			observedReturnAddress)], r11);
		mov(r11, qword_ptr[rsp + 0x38]);
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, observedFlags)], r11);
		mov(r11, qword_ptr[rsp + 0x30]);
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, observedRax)], r11);
		mov(r11, qword_ptr[rsp + 0x28]);
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, observedRcx)], r11);
		mov(r11, qword_ptr[rsp + 0x20]);
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, observedRdx)], r11);
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, observedRbx)], rbx);
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, observedRbp)], rbp);
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, observedRsi)], rsi);
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, observedRdi)], rdi);
		mov(r11, qword_ptr[rsp + 0x18]);
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, observedR8)], r11);
		mov(r11, qword_ptr[rsp + 0x10]);
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, observedR9)], r11);
		mov(r11, qword_ptr[rsp + 0x08]);
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, observedR10)], r11);
		mov(r11, qword_ptr[rsp + 0x00]);
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, observedR11)], r11);
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, observedR12)], r12);
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, observedR13)], r13);
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, observedR14)], r14);
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, observedR15)], r15);

		mov(r11, qword_ptr[rsp + 0x40]);
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, stackGuardLow)], r11);
		for (size_t index = 0; index < std::size(kRemotePlayerBitsetFixtureHomeSpace);
			++index)
		{
			mov(r11, qword_ptr[rsp + 0x48 + (index * 8)]);
			mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, homeSpace) +
				(index * 8)], r11);
		}
		mov(r11, qword_ptr[rsp + 0x68]);
		mov(qword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, stackGuardHigh)], r11);
		movdqu(xmmword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, observedXmm6)],
			xmm6);
		movdqu(xmmword_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, observedXmm7)],
			xmm7);
		mov(eax, static_cast<uint32_t>(branch));
		mov(byte_ptr[r10 + offsetof(RemotePlayerBitsetFixtureResult, branch)], al);

		add(rsp, 0x40);
		sub(rsp, kRemotePlayerBitsetFixtureHookRspOffset);
		movdqu(xmm6, xmmword_ptr[rsp + 0x00]);
		movdqu(xmm7, xmmword_ptr[rsp + 0x10]);
		add(rsp, kRemotePlayerBitsetFixtureFrameSize);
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

static bool RemotePlayerBitsetFixtureCommonPassed(
	const RemotePlayerBitsetFixtureResult& result, uint8_t expectedBranch,
	bool requireInitialFlags)
{
	return result.expectedRsp == result.observedRsp &&
		(result.observedRsp & 0xF) == 0 &&
		result.expectedReturnAddress == result.observedReturnAddress &&
		(!requireInitialFlags || result.expectedFlags == result.observedFlags) &&
		result.stackGuardLow == kRemotePlayerBitsetFixtureStackGuardLow &&
		result.stackGuardHigh == kRemotePlayerBitsetFixtureStackGuardHigh &&
		memcmp(result.homeSpace, kRemotePlayerBitsetFixtureHomeSpace,
			sizeof(kRemotePlayerBitsetFixtureHomeSpace)) == 0 &&
		memcmp(result.observedXmm6, kRemotePlayerBitsetFixtureXmm6,
			sizeof(kRemotePlayerBitsetFixtureXmm6)) == 0 &&
		memcmp(result.observedXmm7, kRemotePlayerBitsetFixtureXmm7,
			sizeof(kRemotePlayerBitsetFixtureXmm7)) == 0 &&
		result.branch == expectedBranch;
}

static const char* RemotePlayerBitsetFixtureCheck(bool passed)
{
	return passed ? "PASS" : "FAIL";
}

static uint32_t ReadRemotePlayerBitsetFixtureNativeWord(
	const uint8_t* manager, uint8_t index)
{
	uint32_t word = 0;
	memcpy(&word, manager + 0x890 + ((index >> 5) * sizeof(word)), sizeof(word));
	return word;
}

static bool TraceRemotePlayerBitsetFixtureCommonChecks(
	uint8_t index, const char* path,
	const RemotePlayerBitsetFixtureResult& result, uint8_t expectedBranch,
	bool requireInitialFlags, uintptr_t continuationAddress)
{
	const bool rsp = result.expectedRsp == result.observedRsp;
	const bool alignment = (result.observedRsp & 0xF) == 0;
	const bool returnAddress =
		result.expectedReturnAddress == result.observedReturnAddress;
	const bool flags = !requireInitialFlags ||
		result.expectedFlags == result.observedFlags;
	const bool lowGuard =
		result.stackGuardLow == kRemotePlayerBitsetFixtureStackGuardLow;
	const bool home = memcmp(result.homeSpace,
		kRemotePlayerBitsetFixtureHomeSpace,
		sizeof(kRemotePlayerBitsetFixtureHomeSpace)) == 0;
	const bool highGuard =
		result.stackGuardHigh == kRemotePlayerBitsetFixtureStackGuardHigh;
	const bool xmm6 = memcmp(result.observedXmm6,
		kRemotePlayerBitsetFixtureXmm6,
		sizeof(kRemotePlayerBitsetFixtureXmm6)) == 0;
	const bool xmm7 = memcmp(result.observedXmm7,
		kRemotePlayerBitsetFixtureXmm7,
		sizeof(kRemotePlayerBitsetFixtureXmm7)) == 0;
	const bool continuation = result.branch == expectedBranch;
	const bool passed = RemotePlayerBitsetFixtureCommonPassed(result,
		expectedBranch, requireInitialFlags);

	trace("Remote-player bitset hook fixture state: label=%s index=%u path=%s "
		"RSP=%s alignment=%s returnAddress=%s RFLAGS=%s "
		"stackGuardLow=%s home=%s stackGuardHigh=%s XMM6=%s XMM7=%s "
		"continuation=%s/0x%llx initialRFLAGS=0x%llx finalRFLAGS=0x%llx "
		"result=%s\n",
		kRemotePlayerBitsetHookLabel, index, path,
		RemotePlayerBitsetFixtureCheck(rsp),
		RemotePlayerBitsetFixtureCheck(alignment),
		RemotePlayerBitsetFixtureCheck(returnAddress),
		requireInitialFlags ? RemotePlayerBitsetFixtureCheck(flags) : "N/A-native",
		RemotePlayerBitsetFixtureCheck(lowGuard),
		RemotePlayerBitsetFixtureCheck(home),
		RemotePlayerBitsetFixtureCheck(highGuard),
		RemotePlayerBitsetFixtureCheck(xmm6),
		RemotePlayerBitsetFixtureCheck(xmm7),
		RemotePlayerBitsetFixtureCheck(continuation),
		static_cast<unsigned long long>(continuationAddress),
		static_cast<unsigned long long>(result.expectedFlags),
		static_cast<unsigned long long>(result.observedFlags),
		RemotePlayerBitsetFixtureCheck(passed));
	return passed;
}

struct RemotePlayerBitsetFixtureDifferenceReporter
{
	uint8_t index;
	const char* fixtureClass;
	const char* expectedSource;
	const char* actualSource;
	const char* firstDifference = nullptr;

	void Scalar(const char* field, uint64_t expected, uint64_t actual)
	{
		if (expected == actual)
		{
			return;
		}
		if (!firstDifference)
		{
			firstDifference = field;
		}
		trace("Remote-player bitset hook fixture difference: label=%s index=%u "
			"class=%s field=%s %s=0x%llx %s=0x%llx\n",
			kRemotePlayerBitsetHookLabel, index, fixtureClass, field,
			expectedSource, static_cast<unsigned long long>(expected),
			actualSource, static_cast<unsigned long long>(actual));
	}

	void Bytes(const char* field, const void* expectedBytes,
		const void* actualBytes, size_t size, size_t displayOffset)
	{
		auto expected = static_cast<const uint8_t*>(expectedBytes);
		auto actual = static_cast<const uint8_t*>(actualBytes);
		for (size_t offset = 0; offset < size; ++offset)
		{
			if (expected[offset] == actual[offset])
			{
				continue;
			}
			if (!firstDifference)
			{
				firstDifference = field;
			}
			trace("Remote-player bitset hook fixture difference: label=%s index=%u "
				"class=%s field=%s byteOffset=0x%zx %s=0x%02x %s=0x%02x\n",
				kRemotePlayerBitsetHookLabel, index, fixtureClass, field,
				displayOffset + offset, expectedSource, expected[offset],
				actualSource, actual[offset]);
		}
	}

	void Buffer(const char* field, const uint8_t* expected,
		const uint8_t* actual, size_t size)
	{
		size_t firstOffset = size;
		size_t differenceCount = 0;
		for (size_t offset = 0; offset < size; ++offset)
		{
			if (expected[offset] != actual[offset])
			{
				if (firstOffset == size)
				{
					firstOffset = offset;
				}
				++differenceCount;
			}
		}
		if (differenceCount == 0)
		{
			return;
		}
		if (!firstDifference)
		{
			firstDifference = field;
		}
		trace("Remote-player bitset hook fixture difference: label=%s index=%u "
			"class=%s field=%s firstByteOffset=0x%zx differingBytes=%zu "
			"%s=0x%02x %s=0x%02x\n",
			kRemotePlayerBitsetHookLabel, index, fixtureClass, field,
			firstOffset, differenceCount, expectedSource, expected[firstOffset],
			actualSource, actual[firstOffset]);
	}

	void Finish() const
	{
		trace("Remote-player bitset hook fixture difference summary: label=%s "
			"index=%u class=%s firstDifferingField=%s\n",
			kRemotePlayerBitsetHookLabel, index, fixtureClass,
			firstDifference ? firstDifference : "aggregate-only");
	}
};

static uint64_t ReadRemotePlayerBitsetFixtureQword(const uint8_t* bytes)
{
	uint64_t value = 0;
	memcpy(&value, bytes, sizeof(value));
	return value;
}
static void TraceRemotePlayerBitsetLowFixtureFailure(uint8_t index,
	const RemotePlayerBitsetFixtureResult& baseline,
	const RemotePlayerBitsetFixtureResult& patched,
	const uint8_t* baselineManager, const uint8_t* patchedManager,
	size_t managerSize)
{
	RemotePlayerBitsetFixtureDifferenceReporter reporter{
		index, "low", "baseline", "patched"
	};
#define REPORT_LOW_SCALAR(field) \
	reporter.Scalar(#field, baseline.field, patched.field)
	REPORT_LOW_SCALAR(expectedRsp);
	REPORT_LOW_SCALAR(observedRsp);

	REPORT_LOW_SCALAR(expectedFlags);
	REPORT_LOW_SCALAR(observedFlags);
	REPORT_LOW_SCALAR(observedRax);
	REPORT_LOW_SCALAR(observedRcx);
	REPORT_LOW_SCALAR(observedRdx);
	REPORT_LOW_SCALAR(observedRbx);
	REPORT_LOW_SCALAR(observedRbp);
	REPORT_LOW_SCALAR(observedRsi);
	REPORT_LOW_SCALAR(observedRdi);
	REPORT_LOW_SCALAR(observedR8);
	REPORT_LOW_SCALAR(observedR9);
	REPORT_LOW_SCALAR(observedR10);
	REPORT_LOW_SCALAR(observedR11);
	REPORT_LOW_SCALAR(observedR12);
	REPORT_LOW_SCALAR(observedR13);
	REPORT_LOW_SCALAR(observedR14);
	REPORT_LOW_SCALAR(observedR15);
	REPORT_LOW_SCALAR(branch);
#undef REPORT_LOW_SCALAR
	reporter.Bytes("stackGuardLow", &baseline.stackGuardLow,
		&patched.stackGuardLow, sizeof(baseline.stackGuardLow), 0x00);
	reporter.Bytes("homeSpace", baseline.homeSpace, patched.homeSpace,
		sizeof(baseline.homeSpace), 0x08);
	reporter.Bytes("stackGuardHigh", &baseline.stackGuardHigh,
		&patched.stackGuardHigh, sizeof(baseline.stackGuardHigh), 0x28);
	reporter.Bytes("XMM6", baseline.observedXmm6, patched.observedXmm6,
		sizeof(baseline.observedXmm6), 0);
	reporter.Bytes("XMM7", baseline.observedXmm7, patched.observedXmm7,
		sizeof(baseline.observedXmm7), 0);
	reporter.Buffer("manager", baselineManager, patchedManager, managerSize);
	trace("Remote-player bitset hook fixture failure state: label=%s index=%u "
		"class=low baselineRFLAGS=0x%llx patchedRFLAGS=0x%llx xor=0x%llx "
		"baselineRSP=0x%llx patchedRSP=0x%llx "
		"baselineXMM6=%016llx%016llx patchedXMM6=%016llx%016llx "
		"baselineXMM7=%016llx%016llx patchedXMM7=%016llx%016llx\n",
		kRemotePlayerBitsetHookLabel, index,
		static_cast<unsigned long long>(baseline.observedFlags),
		static_cast<unsigned long long>(patched.observedFlags),
		static_cast<unsigned long long>(baseline.observedFlags ^ patched.observedFlags),
		static_cast<unsigned long long>(baseline.observedRsp),
		static_cast<unsigned long long>(patched.observedRsp),
		ReadRemotePlayerBitsetFixtureQword(baseline.observedXmm6 + 8),
		ReadRemotePlayerBitsetFixtureQword(baseline.observedXmm6),
		ReadRemotePlayerBitsetFixtureQword(patched.observedXmm6 + 8),
		ReadRemotePlayerBitsetFixtureQword(patched.observedXmm6),
		ReadRemotePlayerBitsetFixtureQword(baseline.observedXmm7 + 8),
		ReadRemotePlayerBitsetFixtureQword(baseline.observedXmm7),
		ReadRemotePlayerBitsetFixtureQword(patched.observedXmm7 + 8),
		ReadRemotePlayerBitsetFixtureQword(patched.observedXmm7));
	reporter.Finish();
}
static void TraceRemotePlayerBitsetHighFixtureFailure(uint8_t index,
	const RemotePlayerBitsetFixtureResult& result, const uint8_t* player,
	const uint8_t* manager, const uint8_t* initialManager, size_t managerSize)
{
	RemotePlayerBitsetFixtureDifferenceReporter reporter{
		index, "high", "expected", "observed"
	};
	reporter.Scalar("RSP", result.expectedRsp, result.observedRsp);
	reporter.Scalar("returnAddress", result.expectedReturnAddress,
		result.observedReturnAddress);
	reporter.Scalar("RFLAGS", result.expectedFlags, result.observedFlags);
	reporter.Scalar("RAX", kRemotePlayerBitsetFixtureRax, result.observedRax);
	reporter.Scalar("RCX", index, result.observedRcx);
	reporter.Scalar("RDX", index, result.observedRdx);
	reporter.Scalar("RBX", reinterpret_cast<uintptr_t>(manager), result.observedRbx);
	reporter.Scalar("RBP", kRemotePlayerBitsetFixtureRbp, result.observedRbp);
	reporter.Scalar("RSI", kRemotePlayerBitsetFixtureRsi, result.observedRsi);
	reporter.Scalar("RDI", reinterpret_cast<uintptr_t>(player), result.observedRdi);
	reporter.Scalar("R8", kRemotePlayerBitsetFixtureR8, result.observedR8);
	reporter.Scalar("R9", kRemotePlayerBitsetFixtureR9, result.observedR9);
	reporter.Scalar("R10", kRemotePlayerBitsetFixtureR10, result.observedR10);
	reporter.Scalar("R11", kRemotePlayerBitsetFixtureR11, result.observedR11);
	reporter.Scalar("R12", kRemotePlayerBitsetFixtureR12, result.observedR12);
	reporter.Scalar("R13", kRemotePlayerBitsetFixtureR13, result.observedR13);
	reporter.Scalar("R14", kRemotePlayerBitsetFixtureR14, result.observedR14);
	reporter.Scalar("R15", kRemotePlayerBitsetFixtureR15, result.observedR15);
	reporter.Scalar("continuation", kRemotePlayerBitsetFixtureHighBranch,
		result.branch);
	reporter.Bytes("stackGuardLow", &kRemotePlayerBitsetFixtureStackGuardLow,
		&result.stackGuardLow, sizeof(result.stackGuardLow), 0x00);
	reporter.Bytes("homeSpace", kRemotePlayerBitsetFixtureHomeSpace,
		result.homeSpace, sizeof(result.homeSpace), 0x08);
	reporter.Bytes("stackGuardHigh", &kRemotePlayerBitsetFixtureStackGuardHigh,
		&result.stackGuardHigh, sizeof(result.stackGuardHigh), 0x28);
	reporter.Bytes("XMM6", kRemotePlayerBitsetFixtureXmm6, result.observedXmm6,
		sizeof(result.observedXmm6), 0);
	reporter.Bytes("XMM7", kRemotePlayerBitsetFixtureXmm7, result.observedXmm7,
		sizeof(result.observedXmm7), 0);
	reporter.Buffer("manager", initialManager, manager, managerSize);
	trace("Remote-player bitset hook fixture failure state: label=%s index=%u "
		"class=high expectedRFLAGS=0x%llx observedRFLAGS=0x%llx xor=0x%llx "
		"expectedRSP=0x%llx observedRSP=0x%llx "
		"expectedXMM6=%016llx%016llx observedXMM6=%016llx%016llx "
		"expectedXMM7=%016llx%016llx observedXMM7=%016llx%016llx\n",
		kRemotePlayerBitsetHookLabel, index,
		static_cast<unsigned long long>(result.expectedFlags),
		static_cast<unsigned long long>(result.observedFlags),
		static_cast<unsigned long long>(result.expectedFlags ^ result.observedFlags),
		static_cast<unsigned long long>(result.expectedRsp),
		static_cast<unsigned long long>(result.observedRsp),
		ReadRemotePlayerBitsetFixtureQword(kRemotePlayerBitsetFixtureXmm6 + 8),
		ReadRemotePlayerBitsetFixtureQword(kRemotePlayerBitsetFixtureXmm6),
		ReadRemotePlayerBitsetFixtureQword(result.observedXmm6 + 8),
		ReadRemotePlayerBitsetFixtureQword(result.observedXmm6),
		ReadRemotePlayerBitsetFixtureQword(kRemotePlayerBitsetFixtureXmm7 + 8),
		ReadRemotePlayerBitsetFixtureQword(kRemotePlayerBitsetFixtureXmm7),
		ReadRemotePlayerBitsetFixtureQword(result.observedXmm7 + 8),
		ReadRemotePlayerBitsetFixtureQword(result.observedXmm7));
	reporter.Finish();
}
template<size_t Size>
static bool AppendRemotePlayerBitsetFixtureTransfer(
	std::array<uint8_t, Size>& code, size_t offset, uintptr_t destination)
{
	static constexpr size_t kTransferSize = 16;
	if (offset > code.size() || kTransferSize > code.size() - offset)
	{
		return false;
	}

	code[offset + 0] = 0x50; // push rax
	code[offset + 1] = 0x48;
	code[offset + 2] = 0xB8; // mov rax, destination
	memcpy(code.data() + offset + 3, &destination, sizeof(destination));
	code[offset + 11] = 0x48;
	code[offset + 12] = 0x87;
	code[offset + 13] = 0x04;
	code[offset + 14] = 0x24; // xchg qword ptr [rsp], rax
	code[offset + 15] = 0xC3; // ret
	return true;
}

static uint8_t* AllocateRemotePlayerBitsetExecutableFixture(
	const uint8_t* bytes, size_t size)
{
	if (!bytes || size == 0)
	{
		return nullptr;
	}

	auto memory = static_cast<uint8_t*>(VirtualAlloc(nullptr, size,
		MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE));
	if (!memory)
	{
		return nullptr;
	}
	memcpy(memory, bytes, size);
	DWORD oldProtection = 0;
	if (!VirtualProtect(memory, size, PAGE_EXECUTE_READ, &oldProtection) ||
		!FlushInstructionCache(GetCurrentProcess(), memory, size))
	{
		VirtualFree(memory, 0, MEM_RELEASE);
		return nullptr;
	}
	return memory;
}

struct RemotePlayerMembershipStorageFixtureEntry : jitasm::Frontend
{
	uintptr_t targetAddress = 0;

	void Init(uintptr_t target)
	{
		targetAddress = target;
	}

	virtual void InternalMain() override
	{
		// Signature: void(uint32_t index). The bridge contract receives the index in EDX.
		mov(edx, ecx);
		push(rax);
		mov(rax, targetAddress);
		xchg(qword_ptr[rsp], rax);
		ret();
	}
};

struct RemotePlayerMembershipStorageFixtureContinuation : jitasm::Frontend
{
	virtual void InternalMain() override
	{
		ret();
	}
};

struct alignas(16) RemotePlayerMembershipStorageFixtureBlock
{
	uint64_t lowCanary = 0;
	RemotePlayerMembershipStorage words{};
	uint64_t highCanary = 0;
};

static void RunRemotePlayerMembershipStorageFixtures()
{
	static constexpr uint64_t kLowCanary = 0x13579BDF2468ACE0;
	static constexpr uint64_t kHighCanary = 0x0ECA8642FDB97531;
	RemotePlayerMembershipStorageFixtureBlock fixtureStorage{};
	static RemotePlayerMembershipStorageFixtureContinuation continuation;
	const uintptr_t continuationAddress =
		reinterpret_cast<uintptr_t>(continuation.GetCode());
	const uintptr_t storageAddress =
		reinterpret_cast<uintptr_t>(fixtureStorage.words.data());
	const auto storageStubBytes = BuildRemotePlayerMembershipStorageStub(
		storageAddress, continuationAddress);
	const char* refusal = ValidateRemotePlayerMembershipStorageStub(
		storageStubBytes, storageAddress, continuationAddress);
	if (refusal)
	{
		FatalError("Remote-player membership storage fixture setup failed for %s: %s",
			kRemotePlayerBitsetHookLabel, refusal);
		return;
	}

	auto storageStub = AllocateRemotePlayerBitsetExecutableFixture(
		storageStubBytes.data(), storageStubBytes.size());
	if (!storageStub)
	{
		FatalError("Remote-player membership storage fixture setup failed for %s: "
			"executable allocation failed", kRemotePlayerBitsetHookLabel);
		return;
	}

	static RemotePlayerMembershipStorageFixtureEntry entry;
	entry.Init(reinterpret_cast<uintptr_t>(storageStub));
	using FixtureFunction = void(*)(uint32_t);
	const auto fixtureFunction = reinterpret_cast<FixtureFunction>(entry.GetCode());
	const auto productionStorageBefore = g_remotePlayersInScope;

	for (uint32_t index : { 0u, 31u, 32u, 63u, 64u, 95u, 96u, 127u })
	{
		fixtureStorage.lowCanary = kLowCanary;
		fixtureStorage.words.fill(0);
		fixtureStorage.highCanary = kHighCanary;
		fixtureFunction(index);

		const size_t targetWord = index / kBitsSize;
		const uint32_t bit = index % kBitsSize;
		const uint32_t mask = uint32_t(1) << bit;
		RemotePlayerMembershipStorage expected{};
		expected[targetWord] = mask;
		bool neighborsUnchanged = true;
		for (size_t word = 0; word < fixtureStorage.words.size(); ++word)
		{
			if (word != targetWord && fixtureStorage.words[word] != 0)
			{
				neighborsUnchanged = false;
			}
		}
		const bool targetCorrect = fixtureStorage.words[targetWord] == mask;
		const bool nativeContract = index < kOriginalPlayers ?
			fixtureStorage.words[0] == mask : fixtureStorage.words[0] == 0;
		const bool canaries = fixtureStorage.lowCanary == kLowCanary &&
			fixtureStorage.highCanary == kHighCanary;
		const bool passed = fixtureStorage.words == expected && targetCorrect &&
			neighborsUnchanged && nativeContract && canaries;
		trace("Remote-player membership storage fixture: label=%s index=%u "
			"accepted=true targetWord=%zu bit=%u mask=0x%08x nativeWord=0x%08x "
			"target=%s neighbors=%s nativeContract=%s canaries=%s result=%s\n",
			kRemotePlayerBitsetHookLabel, index, targetWord, bit, mask,
			fixtureStorage.words[0], RemotePlayerBitsetFixtureCheck(targetCorrect),
			RemotePlayerBitsetFixtureCheck(neighborsUnchanged),
			RemotePlayerBitsetFixtureCheck(nativeContract),
			RemotePlayerBitsetFixtureCheck(canaries),
			RemotePlayerBitsetFixtureCheck(passed));
		if (!passed)
		{
			VirtualFree(storageStub, 0, MEM_RELEASE);
			FatalError("Remote-player membership storage fixture failed for %s at "
				"index %u", kRemotePlayerBitsetHookLabel, index);
			return;
		}
	}

	for (uint32_t index : { 128u, 255u })
	{
		fixtureStorage.lowCanary = kLowCanary;
		fixtureStorage.words.fill(0);
		fixtureStorage.highCanary = kHighCanary;
		fixtureFunction(index);
		const bool storageUnchanged = std::all_of(fixtureStorage.words.begin(),
			fixtureStorage.words.end(), [](uint32_t word) { return word == 0; });
		const bool canaries = fixtureStorage.lowCanary == kLowCanary &&
			fixtureStorage.highCanary == kHighCanary;
		const bool passed = storageUnchanged && canaries;
		trace("Remote-player membership storage fixture: label=%s index=%u "
			"accepted=false reason=index-out-of-range storageUnchanged=%s "
			"canaries=%s result=%s\n", kRemotePlayerBitsetHookLabel, index,
			RemotePlayerBitsetFixtureCheck(storageUnchanged),
			RemotePlayerBitsetFixtureCheck(canaries),
			RemotePlayerBitsetFixtureCheck(passed));
		if (!passed)
		{
			VirtualFree(storageStub, 0, MEM_RELEASE);
			FatalError("Remote-player membership storage out-of-range fixture failed "
				"for %s at index %u", kRemotePlayerBitsetHookLabel, index);
			return;
		}
	}

	const bool productionStorageUnchanged =
		g_remotePlayersInScope == productionStorageBefore;
	trace("Remote-player membership storage fixture summary: label=%s "
		"productionStorageUnchanged=%s result=%s\n",
		kRemotePlayerBitsetHookLabel,
		RemotePlayerBitsetFixtureCheck(productionStorageUnchanged),
		RemotePlayerBitsetFixtureCheck(productionStorageUnchanged));
	VirtualFree(storageStub, 0, MEM_RELEASE);
	if (!productionStorageUnchanged)
	{
		FatalError("Remote-player membership storage fixture modified production "
			"storage for %s", kRemotePlayerBitsetHookLabel);
	}
}

#ifdef _DEBUG
struct alignas(16) ScopeStateFixturePlayer
{
	void* vtbl = nullptr;
	uint8_t pad[16] = {};
	uint8_t activePlayerIndex = 0;
	uint8_t physicalIndex = 0;

	CNetGamePlayer* AsPlayer()
	{
		return reinterpret_cast<CNetGamePlayer*>(this);
	}
};

struct alignas(16) ScopeStateFixtureObject
{
	void* vtbl = nullptr;
	rage::CNetworkSyncDataULBase syncData{};

	rage::netObject* AsObject()
	{
		return reinterpret_cast<rage::netObject*>(this);
	}
};

static uint32_t g_mockNativeScopeWords[65536] = {};
static uint32_t MockNativeSetScopeState(rage::netObject* obj, CNetGamePlayer* player)
{
	uint8_t idx = player->physicalPlayerIndex();
	uint16_t id = obj->GetObjectId();
	g_mockNativeScopeWords[id] |= (uint32_t(1) << idx);
	return g_mockNativeScopeWords[id];
}

static void RunNetObjectScopeStateFixtures()
{
	ScopeStateFixtureObject dummyObj1{};
	dummyObj1.syncData.objectId = 100;
	ScopeStateFixtureObject dummyObj2{};
	dummyObj2.syncData.objectId = 200;

	memset(g_netObjScopeState[100], 0, sizeof(g_netObjScopeState[100]));
	memset(g_netObjScopeState[200], 0, sizeof(g_netObjScopeState[200]));
	memset(g_mockNativeScopeWords, 0, sizeof(g_mockNativeScopeWords));

	const auto productionStorageBefore = g_remotePlayersInScope;
	const auto origNativeFunc = g_netObject__setScopeState;
	g_netObject__setScopeState = MockNativeSetScopeState;

	ScopeStateFixturePlayer dummyPlayer{};

	for (uint32_t index : { 0u, 31u, 32u, 63u, 64u, 95u, 96u, 127u })
	{
		dummyPlayer.physicalIndex = static_cast<uint8_t>(index);
		const uint32_t result = netObject__setScopeState(dummyObj1.AsObject(), dummyPlayer.AsPlayer());

		if (index < 32)
		{
			const uint32_t expectedNative = uint32_t(1) << index;
			const bool nativeOk = (result == expectedNative) && (g_mockNativeScopeWords[100] == expectedNative);
			bool extZero = true;
			for (size_t i = 0; i < kBitsetArraySize; ++i)
			{
				if (g_netObjScopeState[100][i] != 0)
				{
					extZero = false;
				}
			}
			bool obj2Clean = true;
			for (size_t i = 0; i < kBitsetArraySize; ++i)
			{
				if (g_netObjScopeState[200][i] != 0)
				{
					obj2Clean = false;
				}
			}
			const bool passed = nativeOk && extZero && obj2Clean;
			trace("Scope-state fixture: index=%u low-path result=0x%08x nativeOk=%s extZero=%s obj2Clean=%s passed=%s\n",
				index, result,
				RemotePlayerBitsetFixtureCheck(nativeOk),
				RemotePlayerBitsetFixtureCheck(extZero),
				RemotePlayerBitsetFixtureCheck(obj2Clean),
				RemotePlayerBitsetFixtureCheck(passed));
			if (!passed)
			{
				g_netObject__setScopeState = origNativeFunc;
				FatalError("NetObject scope-state fixture failed for low physical index %u", index);
				return;
			}
		}
		else
		{
			const uint32_t targetWord = (index / kBitsSize) - 1;
			const uint32_t bit = index % kBitsSize;
			const uint32_t expectedMask = uint32_t(1) << bit;

			const bool wordOk = (g_netObjScopeState[100][targetWord] & expectedMask) != 0;
			const bool retOk = (result == g_netObjScopeState[100][targetWord]);
			bool obj2Clean = true;
			for (size_t i = 0; i < kBitsetArraySize; ++i)
			{
				if (g_netObjScopeState[200][i] != 0)
				{
					obj2Clean = false;
				}
			}
			const bool passed = wordOk && retOk && obj2Clean;
			trace("Scope-state fixture: index=%u high-path targetWord=%u bit=%u mask=0x%08x wordVal=0x%08x retOk=%s obj2Clean=%s passed=%s\n",
				index, targetWord, bit, expectedMask, g_netObjScopeState[100][targetWord],
				RemotePlayerBitsetFixtureCheck(retOk),
				RemotePlayerBitsetFixtureCheck(obj2Clean),
				RemotePlayerBitsetFixtureCheck(passed));
			if (!passed)
			{
				g_netObject__setScopeState = origNativeFunc;
				FatalError("NetObject scope-state fixture failed for high physical index %u", index);
				return;
			}
		}
	}

	for (uint32_t index : { 128u, 255u })
	{
		dummyPlayer.physicalIndex = static_cast<uint8_t>(index);
		uint32_t obj1Before[kBitsetArraySize];
		uint32_t obj2Before[kBitsetArraySize];
		memcpy(obj1Before, g_netObjScopeState[100], sizeof(obj1Before));
		memcpy(obj2Before, g_netObjScopeState[200], sizeof(obj2Before));

		const uint32_t result = netObject__setScopeState(dummyObj1.AsObject(), dummyPlayer.AsPlayer());

		const bool rejected = (result == 0);
		const bool obj1Unchanged = (memcmp(obj1Before, g_netObjScopeState[100], sizeof(obj1Before)) == 0);
		const bool obj2Unchanged = (memcmp(obj2Before, g_netObjScopeState[200], sizeof(obj2Before)) == 0);
		const bool passed = rejected && obj1Unchanged && obj2Unchanged;
		trace("Scope-state fixture: index=%u out-of-range rejected=%s obj1Unchanged=%s obj2Unchanged=%s passed=%s\n",
			index,
			RemotePlayerBitsetFixtureCheck(rejected),
			RemotePlayerBitsetFixtureCheck(obj1Unchanged),
			RemotePlayerBitsetFixtureCheck(obj2Unchanged),
			RemotePlayerBitsetFixtureCheck(passed));
		if (!passed)
		{
			g_netObject__setScopeState = origNativeFunc;
			FatalError("NetObject scope-state out-of-range fixture failed for index %u", index);
			return;
		}
	}

	ClearNetObject(dummyObj1.AsObject());
	bool clearPassed = true;
	for (size_t i = 0; i < kBitsetArraySize; ++i)
	{
		if (g_netObjScopeState[100][i] != 0)
		{
			clearPassed = false;
		}
	}
	trace("Scope-state fixture: ClearNetObject reset=%s\n", RemotePlayerBitsetFixtureCheck(clearPassed));
	if (!clearPassed)
	{
		g_netObject__setScopeState = origNativeFunc;
		FatalError("NetObject scope-state ClearNetObject fixture failed");
		return;
	}

	const bool globalMembershipUnchanged = (g_remotePlayersInScope == productionStorageBefore);
	trace("Scope-state fixture: globalMembershipUnchanged=%s\n", RemotePlayerBitsetFixtureCheck(globalMembershipUnchanged));
	if (!globalMembershipUnchanged)
	{
		g_netObject__setScopeState = origNativeFunc;
		FatalError("NetObject scope-state fixture mutated global g_remotePlayersInScope storage");
		return;
	}

	g_netObject__setScopeState = origNativeFunc;
}

static void RunObjectIdSafetyFixtures()
{
	ScopeStateFixtureObject validObj0{};
	validObj0.syncData.objectId = 0;
	ScopeStateFixtureObject validObj1{};
	validObj1.syncData.objectId = 1;
	ScopeStateFixtureObject validObjMax{};
	validObjMax.syncData.objectId = 65534;

	ScopeStateFixtureObject invalidObj{};
	invalidObj.syncData.objectId = 65535; // 0xFFFF

	ScopeStateFixturePlayer testPlayer{};
	testPlayer.physicalIndex = 35; // High physical index

	// 1. Verify invalid object ID 65535 performs no writes in ClearNetObject / SetupNetObject
	ClearNetObject(invalidObj.AsObject());
	SetupNetObject(invalidObj.AsObject());

	// 2. Verify invalid object ID 65535 is safely rejected by setScopeState
	const uint32_t scopeResult = netObject__setScopeState(invalidObj.AsObject(), testPlayer.AsPlayer());
	const bool scopeRejected = (scopeResult == 0);

	// 3. Verify invalid object ID 65535 is safely rejected by ACK and Targeting helpers
	const bool ackSetResult = netObject__setPlayerAcknowledged(invalidObj.AsObject(), testPlayer.AsPlayer(), true);
	const bool ackIsResult = netObject__IsPlayerAcknowledged(invalidObj.AsObject(), testPlayer.AsPlayer());
	const bool targetSetResult = netObject__setCanBeTargetted(invalidObj.AsObject(), 35, true);
	const bool targetCanResult = netObject__canBeTargetted(invalidObj.AsObject(), 35);

	const bool ackRejected = (!ackSetResult && !ackIsResult);
	const bool targetRejected = (!targetSetResult && !targetCanResult);

	// 4. Verify valid boundary object IDs 0, 1, 65534 function correctly
	ClearNetObject(validObj0.AsObject());
	ClearNetObject(validObj1.AsObject());
	ClearNetObject(validObjMax.AsObject());

	const uint32_t scopeVal0 = netObject__setScopeState(validObj0.AsObject(), testPlayer.AsPlayer());
	const uint32_t scopeValMax = netObject__setScopeState(validObjMax.AsObject(), testPlayer.AsPlayer());

	const bool scopeVal0Ok = (scopeVal0 != 0) && (g_netObjScopeState[0][0] != 0);
	const bool scopeValMaxOk = (scopeValMax != 0) && (g_netObjScopeState[65534][0] != 0);

	const bool passed = scopeRejected && ackRejected && targetRejected && scopeVal0Ok && scopeValMaxOk;

	trace("ObjectId safety fixture: scopeRejected=%s ackRejected=%s targetRejected=%s scopeVal0Ok=%s scopeValMaxOk=%s passed=%s\n",
		RemotePlayerBitsetFixtureCheck(scopeRejected),
		RemotePlayerBitsetFixtureCheck(ackRejected),
		RemotePlayerBitsetFixtureCheck(targetRejected),
		RemotePlayerBitsetFixtureCheck(scopeVal0Ok),
		RemotePlayerBitsetFixtureCheck(scopeValMaxOk),
		RemotePlayerBitsetFixtureCheck(passed));

	if (!passed)
	{
		FatalError("ObjectId safety fixture failed");
		return;
	}

	ClearNetObject(validObj0.AsObject());
	ClearNetObject(validObjMax.AsObject());
}

static void RunObjectAckAndTargetingFixtures()
{
	ScopeStateFixtureObject dummyObj1{};
	dummyObj1.syncData.objectId = 100;
	ScopeStateFixtureObject dummyObj2{};
	dummyObj2.syncData.objectId = 200;

	memset(g_netObjAcknowledgement[100], 0, sizeof(g_netObjAcknowledgement[100]));
	memset(g_netObjAcknowledgement[200], 0, sizeof(g_netObjAcknowledgement[200]));
	memset(g_netObjPlayerTargetting[100], 0, sizeof(g_netObjPlayerTargetting[100]));
	memset(g_netObjPlayerTargetting[200], 0, sizeof(g_netObjPlayerTargetting[200]));

	const auto productionStorageBefore = g_remotePlayersInScope;
	const auto scopeStateBefore = g_netObjScopeState[100];

	ScopeStateFixturePlayer dummyPlayer{};

	// Test boundary indices 32, 63, 64, 95, 96, 127 for ACK
	for (uint32_t index : { 32u, 63u, 64u, 95u, 96u, 127u })
	{
		dummyPlayer.physicalIndex = static_cast<uint8_t>(index);
		const uint32_t targetWord = (index / kBitsSize) - 1;
		const uint32_t bit = index % kBitsSize;
		const uint32_t expectedMask = uint32_t(1) << bit;

		if (bit == 31)
		{
			if (expectedMask != 0x80000000u)
			{
				FatalError("ACK fixture failed: bit 31 mask is not 0x80000000");
				return;
			}
		}

		// Set ACK true
		const uint32_t setRes = netObject__setPlayerAcknowledged(dummyObj1.AsObject(), dummyPlayer.AsPlayer(), true);
		const bool isAck = netObject__IsPlayerAcknowledged(dummyObj1.AsObject(), dummyPlayer.AsPlayer());

		const bool wordOk = (g_netObjAcknowledgement[100][targetWord] & expectedMask) != 0;
		const bool retOk = (setRes == g_netObjAcknowledgement[100][targetWord]);
		const bool isOk = isAck;

		// Repeat set
		const uint32_t setRes2 = netObject__setPlayerAcknowledged(dummyObj1.AsObject(), dummyPlayer.AsPlayer(), true);
		const bool repeatOk = (setRes2 == setRes);

		// Object 2 clean
		bool obj2Clean = true;
		for (size_t i = 0; i < kBitsetArraySize; ++i)
		{
			if (g_netObjAcknowledgement[200][i] != 0)
			{
				obj2Clean = false;
			}
		}

		const bool passed = wordOk && retOk && isOk && repeatOk && obj2Clean;
		trace("ACK fixture: index=%u targetWord=%u bit=%u mask=0x%08x isAck=%s passed=%s\n",
			index, targetWord, bit, expectedMask,
			RemotePlayerBitsetFixtureCheck(isAck),
			RemotePlayerBitsetFixtureCheck(passed));

		if (!passed)
		{
			FatalError("ACK fixture failed for high physical index %u", index);
			return;
		}

		// Clear ACK
		netObject__setPlayerAcknowledged(dummyObj1.AsObject(), dummyPlayer.AsPlayer(), false);
		const bool isCleared = !netObject__IsPlayerAcknowledged(dummyObj1.AsObject(), dummyPlayer.AsPlayer());
		if (!isCleared)
		{
			FatalError("ACK clear fixture failed for high physical index %u", index);
			return;
		}
	}

	// Test boundary indices 32, 63, 64, 95, 96, 127 for Targeting
	for (uint32_t index : { 32u, 63u, 64u, 95u, 96u, 127u })
	{
		const uint32_t targetWord = (index / kBitsSize) - 1;
		const uint32_t bit = index % kBitsSize;
		const uint32_t expectedMask = uint32_t(1) << bit;

		// Set targeting true
		const bool setTargetRes = netObject__setCanBeTargetted(dummyObj1.AsObject(), static_cast<uint8_t>(index), true);
		const bool canTarget = netObject__canBeTargetted(dummyObj1.AsObject(), static_cast<uint8_t>(index));

		const bool wordOk = (g_netObjPlayerTargetting[100][targetWord] & expectedMask) != 0;
		const bool canTargetOk = setTargetRes && canTarget;

		// Clear targeting false
		const bool clearTargetRes = netObject__setCanBeTargetted(dummyObj1.AsObject(), static_cast<uint8_t>(index), false);
		const bool cannotTarget = !netObject__canBeTargetted(dummyObj1.AsObject(), static_cast<uint8_t>(index));
		const bool clearOk = clearTargetRes && cannotTarget;

		const bool passed = wordOk && canTargetOk && clearOk;
		trace("Targeting fixture: index=%u targetWord=%u bit=%u mask=0x%08x canTarget=%s clearOk=%s passed=%s\n",
			index, targetWord, bit, expectedMask,
			RemotePlayerBitsetFixtureCheck(canTarget),
			RemotePlayerBitsetFixtureCheck(clearOk),
			RemotePlayerBitsetFixtureCheck(passed));

		if (!passed)
		{
			FatalError("Targeting fixture failed for high physical index %u", index);
			return;
		}
	}

	// Test invalid indices 128, 255 for ACK and Targeting
	for (uint32_t index : { 128u, 255u })
	{
		dummyPlayer.physicalIndex = static_cast<uint8_t>(index);
		uint32_t ack1Before[kBitsetArraySize];
		uint32_t target1Before[kBitsetArraySize];
		memcpy(ack1Before, g_netObjAcknowledgement[100], sizeof(ack1Before));
		memcpy(target1Before, g_netObjPlayerTargetting[100], sizeof(target1Before));

		const uint32_t ackSet = netObject__setPlayerAcknowledged(dummyObj1.AsObject(), dummyPlayer.AsPlayer(), true);
		const bool ackIs = netObject__IsPlayerAcknowledged(dummyObj1.AsObject(), dummyPlayer.AsPlayer());
		const bool targetSet = netObject__setCanBeTargetted(dummyObj1.AsObject(), static_cast<uint8_t>(index), true);
		const bool targetCan = netObject__canBeTargetted(dummyObj1.AsObject(), static_cast<uint8_t>(index));

		const bool rejected = (ackSet == 0) && (!ackIs) && (!targetSet) && (!targetCan);
		const bool ackUnchanged = (memcmp(ack1Before, g_netObjAcknowledgement[100], sizeof(ack1Before)) == 0);
		const bool targetUnchanged = (memcmp(target1Before, g_netObjPlayerTargetting[100], sizeof(target1Before)) == 0);

		const bool passed = rejected && ackUnchanged && targetUnchanged;
		trace("ACK/Targeting out-of-range fixture: index=%u rejected=%s passed=%s\n",
			index, RemotePlayerBitsetFixtureCheck(rejected), RemotePlayerBitsetFixtureCheck(passed));

		if (!passed)
		{
			FatalError("ACK/Targeting out-of-range fixture failed for index %u", index);
			return;
		}
	}

	// Verify ClearNetObject resets ACK, Scope, and Targeting
	g_netObjAcknowledgement[100][0] = 0x12345678;
	g_netObjPlayerTargetting[100][0] = 0x87654321;
	ClearNetObject(dummyObj1.AsObject());

	bool resetOk = true;
	for (size_t i = 0; i < kBitsetArraySize; ++i)
	{
		if (g_netObjAcknowledgement[100][i] != 0 || g_netObjPlayerTargetting[100][i] != 0)
		{
			resetOk = false;
		}
	}
	if (!resetOk)
	{
		FatalError("ClearNetObject fixture failed for ACK/Targeting storage");
		return;
	}

	// Verify scope state and global membership remained untouched
	const bool scopeStateUnchanged = (memcmp(g_netObjScopeState[100], scopeStateBefore, sizeof(scopeStateBefore)) == 0);
	const bool globalMembershipUnchanged = (g_remotePlayersInScope == productionStorageBefore);

	if (!scopeStateUnchanged || !globalMembershipUnchanged)
	{
		FatalError("ACK/Targeting fixture mutated scope state or global membership storage");
		return;
	}
}

static void RunAtPlayerBitsetsFixtures()
{
	struct CanariedBitset
	{
		uint32_t canaryBefore = 0xDEADBEEF;
		rage::atPlayerBitsets bitset;
		uint32_t canaryAfter = 0xCAFEBABE;
	} fixtureStorage;

	static_assert(sizeof(fixtureStorage.bitset) == 16);

	// Test valid indices 0, 31, 32, 63, 64, 95, 96, 127
	for (uint32_t index : { 0u, 31u, 32u, 63u, 64u, 95u, 96u, 127u })
	{
		fixtureStorage.bitset.Clear();
		const uint8_t physicalIndex = static_cast<uint8_t>(index);
		const uint32_t expectedWord = index / 32;
		const uint32_t bit = index % 32;
		const uint32_t expectedMask = uint32_t(1) << bit;

		if (bit == 31)
		{
			if (expectedMask != 0x80000000u)
			{
				FatalError("atPlayerBitsets fixture failed: bit 31 mask is not 0x80000000");
				return;
			}
		}

		// 1. Fresh storage is clear
		if (fixtureStorage.bitset.IsSet(physicalIndex))
		{
			FatalError("atPlayerBitsets fixture failed: fresh storage not clear for index %u", index);
			return;
		}

		// 2. SetValue sets exact expected word and mask
		fixtureStorage.bitset.SetValue(physicalIndex);

		const uint32_t* words = reinterpret_cast<const uint32_t*>(&fixtureStorage.bitset);
		if (words[expectedWord] != expectedMask)
		{
			FatalError("atPlayerBitsets fixture failed: word %u value 0x%08x != expected 0x%08x",
				expectedWord, words[expectedWord], expectedMask);
			return;
		}

		// 3. IsSet returns true
		if (!fixtureStorage.bitset.IsSet(physicalIndex))
		{
			FatalError("atPlayerBitsets fixture failed: IsSet returned false for index %u", index);
			return;
		}

		// 4. Calling SetValue twice is idempotent
		fixtureStorage.bitset.SetValue(physicalIndex);
		if (words[expectedWord] != expectedMask)
		{
			FatalError("atPlayerBitsets fixture failed: SetValue idempotency failed for index %u", index);
			return;
		}

		// 5. Neighboring words remain unchanged
		for (uint32_t w = 0; w < 4; ++w)
		{
			if (w != expectedWord && words[w] != 0)
			{
				FatalError("atPlayerBitsets fixture failed: neighbor word %u modified for index %u", w, index);
				return;
			}
		}

		// 6. Canaries intact
		if (fixtureStorage.canaryBefore != 0xDEADBEEF || fixtureStorage.canaryAfter != 0xCAFEBABE)
		{
			FatalError("atPlayerBitsets fixture failed: memory canary corrupted for index %u", index);
			return;
		}

		// 7. ClearValue clears only requested bit
		fixtureStorage.bitset.ClearValue(physicalIndex);
		if (fixtureStorage.bitset.IsSet(physicalIndex) || words[expectedWord] != 0)
		{
			FatalError("atPlayerBitsets fixture failed: ClearValue failed to clear bit for index %u", index);
			return;
		}
	}

	// Test invalid indices 128, 255
	fixtureStorage.bitset.Clear();
	const uint8_t rawBefore[16] = {};

	for (uint32_t invalidIdx : { 128u, 255u })
	{
		const uint8_t physicalIndex = static_cast<uint8_t>(invalidIdx);

		if (fixtureStorage.bitset.IsSet(physicalIndex))
		{
			FatalError("atPlayerBitsets fixture failed: IsSet returned true for invalid index %u", invalidIdx);
			return;
		}

		fixtureStorage.bitset.SetValue(physicalIndex);
		if (memcmp(&fixtureStorage.bitset, rawBefore, 16) != 0)
		{
			FatalError("atPlayerBitsets fixture failed: SetValue wrote to invalid index %u", invalidIdx);
			return;
		}

		fixtureStorage.bitset.ClearValue(physicalIndex);
		if (memcmp(&fixtureStorage.bitset, rawBefore, 16) != 0)
		{
			FatalError("atPlayerBitsets fixture failed: ClearValue wrote to invalid index %u", invalidIdx);
			return;
		}

		if (fixtureStorage.canaryBefore != 0xDEADBEEF || fixtureStorage.canaryAfter != 0xCAFEBABE)
		{
			FatalError("atPlayerBitsets fixture failed: memory canary corrupted for invalid index %u", invalidIdx);
			return;
		}
	}

	trace("atPlayerBitsets fixture: all valid (0..127) and invalid (128, 255) checks passed\n");
}
#endif
static void RunRemotePlayerBitsetNegativeFixture()
{
	std::array<uint8_t, kRemotePlayerBitsetOverwriteSize> mutated{};
	memcpy(mutated.data(), kRemotePlayerBitsetOverwrittenBytes, mutated.size());
	mutated[0] ^= 0x01;
	const auto before = mutated;

	RemotePlayerBitsetHookPreflight preflight;
	preflight.refusalReason = ValidateRemotePlayerBitsetHookBytes(
		mutated.data(), mutated.size());
	bool applicationEntered = false;
	const bool accepted = BeginRemotePlayerBitsetHookApplication(
		preflight, &applicationEntered);
	const bool unchanged = mutated == before;
	const bool passed = preflight.refusalReason && !accepted &&
		!applicationEntered && unchanged;
	trace("Remote-player bitset hook negative fixture: label=%s mutation=opcode "
		"reason=%s applicationEntered=%s unchanged=%s result=%s\n",
		kRemotePlayerBitsetHookLabel,
		preflight.refusalReason ? preflight.refusalReason : "unexpectedly accepted",
		applicationEntered ? "true" : "false", unchanged ? "true" : "false",
		passed ? "PASS" : "FAIL");
	if (!passed)
	{
		FatalError("Remote-player bitset hook negative fixture failed for %s",
			kRemotePlayerBitsetHookLabel);
	}
}

static bool RemotePlayerBitsetHighFixturePassed(
	const RemotePlayerBitsetFixtureResult& result,
	uint8_t index, const uint8_t* player, const uint8_t* manager)
{
	return RemotePlayerBitsetFixtureCommonPassed(result,
			kRemotePlayerBitsetFixtureHighBranch, true) &&
		result.observedRax == kRemotePlayerBitsetFixtureRax &&
		result.observedRcx == index && result.observedRdx == index &&
		result.observedRbx == reinterpret_cast<uintptr_t>(manager) &&
		result.observedRbp == kRemotePlayerBitsetFixtureRbp &&
		result.observedRsi == kRemotePlayerBitsetFixtureRsi &&
		result.observedRdi == reinterpret_cast<uintptr_t>(player) &&
		result.observedR8 == kRemotePlayerBitsetFixtureR8 &&
		result.observedR9 == kRemotePlayerBitsetFixtureR9 &&
		result.observedR10 == kRemotePlayerBitsetFixtureR10 &&
		result.observedR11 == kRemotePlayerBitsetFixtureR11 &&
		result.observedR12 == kRemotePlayerBitsetFixtureR12 &&
		result.observedR13 == kRemotePlayerBitsetFixtureR13 &&
		result.observedR14 == kRemotePlayerBitsetFixtureR14 &&
		result.observedR15 == kRemotePlayerBitsetFixtureR15;
}

static void RunRemotePlayerBitsetExecutableFixtures()
{
	static RemotePlayerBitsetFixtureContinuation lowContinuation;
	static RemotePlayerBitsetFixtureContinuation highContinuation;
	lowContinuation.Init(kRemotePlayerBitsetFixtureLowBranch);
	highContinuation.Init(kRemotePlayerBitsetFixtureHighBranch);
	const uintptr_t lowContinuationAddress =
		reinterpret_cast<uintptr_t>(lowContinuation.GetCode());
	const uintptr_t highContinuationAddress =
		reinterpret_cast<uintptr_t>(highContinuation.GetCode());

	static constexpr size_t kPreservingTransferSize = 16;
	std::array<uint8_t, kRemotePlayerBitsetNativeUpdateSize +
		kPreservingTransferSize> nativeUpdateCode{};
	memcpy(nativeUpdateCode.data(), kRemotePlayerBitsetNativeUpdateBytes,
		kRemotePlayerBitsetNativeUpdateSize);
	if (!AppendRemotePlayerBitsetFixtureTransfer(nativeUpdateCode,
			kRemotePlayerBitsetNativeUpdateSize, lowContinuationAddress))
	{
		FatalError("Remote-player bitset hook fixture setup failed for %s: "
			"native continuation transfer overflowed", kRemotePlayerBitsetHookLabel);
		return;
	}
	auto nativeUpdate = AllocateRemotePlayerBitsetExecutableFixture(
		nativeUpdateCode.data(), nativeUpdateCode.size());
	if (!nativeUpdate)
	{
		FatalError("Remote-player bitset hook fixture setup failed for %s: "
			"native update allocation failed", kRemotePlayerBitsetHookLabel);
		return;
	}

	std::array<uint8_t, kRemotePlayerBitsetOverwriteSize +
		kRemotePlayerBitsetNativeUpdateSize + kPreservingTransferSize>
		baselineCode{};
	memcpy(baselineCode.data(), kRemotePlayerBitsetOverwrittenBytes,
		kRemotePlayerBitsetOverwriteSize);
	memcpy(baselineCode.data() + kRemotePlayerBitsetOverwriteSize,
		kRemotePlayerBitsetNativeUpdateBytes, kRemotePlayerBitsetNativeUpdateSize);
	if (!AppendRemotePlayerBitsetFixtureTransfer(baselineCode,
			kRemotePlayerBitsetOverwriteSize + kRemotePlayerBitsetNativeUpdateSize,
			lowContinuationAddress))
	{
		VirtualFree(nativeUpdate, 0, MEM_RELEASE);
		FatalError("Remote-player bitset hook fixture setup failed for %s: "
			"baseline continuation transfer overflowed", kRemotePlayerBitsetHookLabel);
		return;
	}
	auto baseline = AllocateRemotePlayerBitsetExecutableFixture(
		baselineCode.data(), baselineCode.size());
	if (!baseline)
	{
		VirtualFree(nativeUpdate, 0, MEM_RELEASE);
		FatalError("Remote-player bitset hook fixture setup failed for %s: "
			"baseline allocation failed", kRemotePlayerBitsetHookLabel);
		return;
	}

	const auto trampolineCode = BuildRemotePlayerBitsetTrampoline(
		reinterpret_cast<uintptr_t>(nativeUpdate), highContinuationAddress);
	const char* trampolineRefusal = ValidateRemotePlayerBitsetTrampoline(
		trampolineCode, reinterpret_cast<uintptr_t>(nativeUpdate),
		highContinuationAddress);
	auto trampoline = trampolineRefusal ? nullptr :
		AllocateRemotePlayerBitsetExecutableFixture(trampolineCode.data(),
			trampolineCode.size());
	if (!trampoline)
	{
		VirtualFree(baseline, 0, MEM_RELEASE);
		VirtualFree(nativeUpdate, 0, MEM_RELEASE);
		FatalError("Remote-player bitset hook fixture setup failed for %s: %s",
			kRemotePlayerBitsetHookLabel,
			trampolineRefusal ? trampolineRefusal : "trampoline allocation failed");
		return;
	}

	static RemotePlayerBitsetFixtureEntry baselineEntry;
	static RemotePlayerBitsetFixtureEntry patchedEntry;
	baselineEntry.Init(reinterpret_cast<uintptr_t>(baseline));
	patchedEntry.Init(reinterpret_cast<uintptr_t>(trampoline));
	using FixtureFunction = void(*)(uint8_t, uint8_t*, uint8_t*);
	const auto baselineFunction = reinterpret_cast<FixtureFunction>(baselineEntry.GetCode());
	const auto patchedFunction = reinterpret_cast<FixtureFunction>(patchedEntry.GetCode());

	alignas(16) std::array<uint8_t, 0x20> player{};
	alignas(16) std::array<uint8_t, 0x8C0> manager{};
	manager.fill(0x5A);
	memset(manager.data() + 0x890, 0, sizeof(uint32_t) * 8);
	const auto initialManager = manager;

	for (uint8_t index : { uint8_t(0), uint8_t(31) })
	{
		player.fill(0);
		player[0x19] = index;
		manager = initialManager;
		memset(&g_remotePlayerBitsetFixtureResult, 0,
			sizeof(g_remotePlayerBitsetFixtureResult));
		baselineFunction(index, player.data(), manager.data());
		const auto baselineResult = g_remotePlayerBitsetFixtureResult;
		const auto baselineManager = manager;

		manager = initialManager;
		memset(&g_remotePlayerBitsetFixtureResult, 0,
			sizeof(g_remotePlayerBitsetFixtureResult));
		patchedFunction(index, player.data(), manager.data());
		const auto patchedResult = g_remotePlayerBitsetFixtureResult;
		const bool baselineCommon = TraceRemotePlayerBitsetFixtureCommonChecks(
			index, "baseline", baselineResult, kRemotePlayerBitsetFixtureLowBranch,
			false, lowContinuationAddress);
		const bool patchedCommon = TraceRemotePlayerBitsetFixtureCommonChecks(
			index, "patched", patchedResult, kRemotePlayerBitsetFixtureLowBranch,
			false, lowContinuationAddress);

		auto baselineComparable = baselineResult;
		auto patchedComparable = patchedResult;
		// Each wrapper is called from a different instruction, so validate each
		// return address locally but exclude the address values from cross-path equality.
		baselineComparable.expectedReturnAddress = 0;
		baselineComparable.observedReturnAddress = 0;
		patchedComparable.expectedReturnAddress = 0;
		patchedComparable.observedReturnAddress = 0;
		const bool stateEquivalent = memcmp(&baselineComparable,
			&patchedComparable, sizeof(baselineComparable)) == 0;
		const bool managerEquivalent = baselineManager == manager;
		const uint32_t initialNativeWord =
			ReadRemotePlayerBitsetFixtureNativeWord(initialManager.data(), index);
		const uint32_t expectedNativeWord = initialNativeWord |
			(uint32_t(1) << (index & 0x1F));
		const uint32_t baselineNativeWord =
			ReadRemotePlayerBitsetFixtureNativeWord(baselineManager.data(), index);
		const uint32_t patchedNativeWord =
			ReadRemotePlayerBitsetFixtureNativeWord(manager.data(), index);
		const bool nativeWord = baselineNativeWord == expectedNativeWord &&
			patchedNativeWord == expectedNativeWord;
		const bool passed = baselineCommon && patchedCommon && stateEquivalent &&
			managerEquivalent && nativeWord;

#define LOW_REGISTER_CHECK(field) \
	RemotePlayerBitsetFixtureCheck(baselineResult.field == patchedResult.field)
		trace("Remote-player bitset hook fixture registers: label=%s index=%u "
			"class=low RAX=%s RBX=%s RCX=%s RDX=%s RSI=%s RDI=%s RBP=%s "
			"R8=%s R9=%s R10=%s R11=%s R12=%s R13=%s R14=%s R15=%s\n",
			kRemotePlayerBitsetHookLabel, index,
			LOW_REGISTER_CHECK(observedRax), LOW_REGISTER_CHECK(observedRbx),
			LOW_REGISTER_CHECK(observedRcx), LOW_REGISTER_CHECK(observedRdx),
			LOW_REGISTER_CHECK(observedRsi), LOW_REGISTER_CHECK(observedRdi),
			LOW_REGISTER_CHECK(observedRbp), LOW_REGISTER_CHECK(observedR8),
			LOW_REGISTER_CHECK(observedR9), LOW_REGISTER_CHECK(observedR10),
			LOW_REGISTER_CHECK(observedR11), LOW_REGISTER_CHECK(observedR12),
			LOW_REGISTER_CHECK(observedR13), LOW_REGISTER_CHECK(observedR14),
			LOW_REGISTER_CHECK(observedR15));
#undef LOW_REGISTER_CHECK
		trace("Remote-player bitset hook fixture comparison: label=%s index=%u "
			"class=low replayECX=%s/0x%llx replayEDX=%s/0x%llx "
			"finalRFLAGS=%s baseline=0x%llx patched=0x%llx xor=0x%llx "
			"initialRFLAGS=0x%llx nativeWord=%s baseline=0x%08x patched=0x%08x "
			"state=%s manager=%s continuation=low/0x%llx result=%s\n",
			kRemotePlayerBitsetHookLabel, index,
			RemotePlayerBitsetFixtureCheck(
				baselineResult.observedRcx == (index & 0x1F) &&
				patchedResult.observedRcx == (index & 0x1F)),
			static_cast<unsigned long long>(patchedResult.observedRcx),
			RemotePlayerBitsetFixtureCheck(
				baselineResult.observedRdx == (index >> 5) &&
				patchedResult.observedRdx == (index >> 5)),
			static_cast<unsigned long long>(patchedResult.observedRdx),
			RemotePlayerBitsetFixtureCheck(
				baselineResult.observedFlags == patchedResult.observedFlags),
			static_cast<unsigned long long>(baselineResult.observedFlags),
			static_cast<unsigned long long>(patchedResult.observedFlags),
			static_cast<unsigned long long>(
				baselineResult.observedFlags ^ patchedResult.observedFlags),
			static_cast<unsigned long long>(baselineResult.expectedFlags),
			RemotePlayerBitsetFixtureCheck(nativeWord), baselineNativeWord,
			patchedNativeWord, RemotePlayerBitsetFixtureCheck(stateEquivalent),
			RemotePlayerBitsetFixtureCheck(managerEquivalent),
			static_cast<unsigned long long>(lowContinuationAddress),
			RemotePlayerBitsetFixtureCheck(passed));
		if (!passed)
		{
			TraceRemotePlayerBitsetLowFixtureFailure(index, baselineResult,
				patchedResult, baselineManager.data(), manager.data(), manager.size());
			VirtualFree(trampoline, 0, MEM_RELEASE);
			VirtualFree(baseline, 0, MEM_RELEASE);
			VirtualFree(nativeUpdate, 0, MEM_RELEASE);
			FatalError("Remote-player bitset hook low-index fixture failed for %s "
				"at index %u", kRemotePlayerBitsetHookLabel, index);
			return;
		}
	}

	for (uint8_t index : { uint8_t(32), uint8_t(127), uint8_t(128) })
	{
		player.fill(0);
		player[0x19] = index;
		manager = initialManager;
		memset(&g_remotePlayerBitsetFixtureResult, 0,
			sizeof(g_remotePlayerBitsetFixtureResult));
		patchedFunction(index, player.data(), manager.data());
		const auto result = g_remotePlayerBitsetFixtureResult;
		const bool common = TraceRemotePlayerBitsetFixtureCommonChecks(index,
			"patched", result, kRemotePlayerBitsetFixtureHighBranch, true,
			highContinuationAddress);
		const bool managerUnchanged = manager == initialManager;
		const uint32_t initialNativeWord =
			ReadRemotePlayerBitsetFixtureNativeWord(initialManager.data(), index);
		const uint32_t patchedNativeWord =
			ReadRemotePlayerBitsetFixtureNativeWord(manager.data(), index);
		const bool nativeWordUnchanged = patchedNativeWord == initialNativeWord;
		const bool passed = common && RemotePlayerBitsetHighFixturePassed(result,
			index, player.data(), manager.data()) && managerUnchanged &&
			nativeWordUnchanged;

#define HIGH_REGISTER_CHECK(field, expected) \
	RemotePlayerBitsetFixtureCheck(result.field == (expected))
		trace("Remote-player bitset hook fixture registers: label=%s index=%u "
			"class=high RAX=%s RBX=%s RCX=%s RDX=%s RSI=%s RDI=%s RBP=%s "
			"R8=%s R9=%s R10=%s R11=%s R12=%s R13=%s R14=%s R15=%s\n",
			kRemotePlayerBitsetHookLabel, index,
			HIGH_REGISTER_CHECK(observedRax, kRemotePlayerBitsetFixtureRax),
			HIGH_REGISTER_CHECK(observedRbx, reinterpret_cast<uintptr_t>(manager.data())),
			HIGH_REGISTER_CHECK(observedRcx, index),
			HIGH_REGISTER_CHECK(observedRdx, index),
			HIGH_REGISTER_CHECK(observedRsi, kRemotePlayerBitsetFixtureRsi),
			HIGH_REGISTER_CHECK(observedRdi, reinterpret_cast<uintptr_t>(player.data())),
			HIGH_REGISTER_CHECK(observedRbp, kRemotePlayerBitsetFixtureRbp),
			HIGH_REGISTER_CHECK(observedR8, kRemotePlayerBitsetFixtureR8),
			HIGH_REGISTER_CHECK(observedR9, kRemotePlayerBitsetFixtureR9),
			HIGH_REGISTER_CHECK(observedR10, kRemotePlayerBitsetFixtureR10),
			HIGH_REGISTER_CHECK(observedR11, kRemotePlayerBitsetFixtureR11),
			HIGH_REGISTER_CHECK(observedR12, kRemotePlayerBitsetFixtureR12),
			HIGH_REGISTER_CHECK(observedR13, kRemotePlayerBitsetFixtureR13),
			HIGH_REGISTER_CHECK(observedR14, kRemotePlayerBitsetFixtureR14),
			HIGH_REGISTER_CHECK(observedR15, kRemotePlayerBitsetFixtureR15));
#undef HIGH_REGISTER_CHECK
		trace("Remote-player bitset hook fixture comparison: label=%s index=%u "
			"class=high replayECX=%s/0x%llx replayEDX=%s/0x%llx "
			"RFLAGS=%s initial=0x%llx final=0x%llx xor=0x%llx "
			"nativeWord=%s initial=0x%08x patched=0x%08x manager=%s "
			"continuation=high/0x%llx result=%s\n",
			kRemotePlayerBitsetHookLabel, index,
			RemotePlayerBitsetFixtureCheck(result.observedRcx == index),
			static_cast<unsigned long long>(result.observedRcx),
			RemotePlayerBitsetFixtureCheck(result.observedRdx == index),
			static_cast<unsigned long long>(result.observedRdx),
			RemotePlayerBitsetFixtureCheck(
				result.expectedFlags == result.observedFlags),
			static_cast<unsigned long long>(result.expectedFlags),
			static_cast<unsigned long long>(result.observedFlags),
			static_cast<unsigned long long>(result.expectedFlags ^ result.observedFlags),
			RemotePlayerBitsetFixtureCheck(nativeWordUnchanged), initialNativeWord,
			patchedNativeWord, RemotePlayerBitsetFixtureCheck(managerUnchanged),
			static_cast<unsigned long long>(highContinuationAddress),
			RemotePlayerBitsetFixtureCheck(passed));
		if (!passed)
		{
			TraceRemotePlayerBitsetHighFixtureFailure(index, result, player.data(),
				manager.data(), initialManager.data(), manager.size());
			VirtualFree(trampoline, 0, MEM_RELEASE);
			VirtualFree(baseline, 0, MEM_RELEASE);
			VirtualFree(nativeUpdate, 0, MEM_RELEASE);
			FatalError("Remote-player bitset hook high-index fixture failed for %s "
				"at index %u", kRemotePlayerBitsetHookLabel, index);
			return;
		}
	}

	VirtualFree(trampoline, 0, MEM_RELEASE);
	VirtualFree(baseline, 0, MEM_RELEASE);
	VirtualFree(nativeUpdate, 0, MEM_RELEASE);
}
#endif

static bool InstallRemotePlayerBitsetHook()
{
	auto pattern = hook::pattern(
		"48 8B CF FF 50 ? 48 8B C8 E8 ? ? ? ? 84 C0 74 ? "
		"0F B6 4F 19 8B D1 83 E1 1F 48 C1 EA 05 "
		"8B 84 93 90 08 00 00 0F AB C8 89 84 93 90 08 00 00 "
		"83 BB 9C 02 00 00 1F 72 ?");
	if (pattern.size() != 1)
	{
		RemotePlayerBitsetHookPreflight preflight;
		preflight.refusalReason = pattern.size() == 0 ?
			"unique hook signature was not found" :
			"hook signature matched more than one location";
		RefuseRemotePlayerBitsetHook(preflight);
		return false;
	}

	const uintptr_t patternAddress = reinterpret_cast<uintptr_t>(
		pattern.get(0).get<uint8_t>());
	uintptr_t targetAddress = 0;
	if (!CheckedAddRemotePlayerBitsetAddress(patternAddress, 0x12, &targetAddress))
	{
		RemotePlayerBitsetHookPreflight preflight;
		preflight.refusalReason = "hook target calculation overflows";
		RefuseRemotePlayerBitsetHook(preflight);
		return false;
	}

	auto trampoline = static_cast<uint8_t*>(
		hook::AllocateStubMemory(kRemotePlayerBitsetStubSize));
	auto storageStub = static_cast<uint8_t*>(
		hook::AllocateStubMemory(kRemotePlayerMembershipStorageStubSize));
	auto preflight = PrepareRemotePlayerBitsetHook(
			reinterpret_cast<uint8_t*>(targetAddress), trampoline, storageStub);
	if (preflight.refusalReason)
	{
		RefuseRemotePlayerBitsetHook(preflight);
		return false;
	}

#ifdef _DEBUG
	// Refusal is proven before any fixture or production executable bytes are written.
	RunRemotePlayerBitsetNegativeFixture();
	RunRemotePlayerBitsetExecutableFixtures();
	RunRemotePlayerMembershipStorageFixtures();
	RunNetObjectScopeStateFixtures();
	RunObjectIdSafetyFixtures();
	RunObjectAckAndTargetingFixtures();
	RunAtPlayerBitsetsFixtures();
#endif

	return ApplyRemotePlayerBitsetHook(preflight);
}

static HookFunction hookFunction([]()
{
	// Avoid writing to netPlayerMgrBase remotePlayer bitset with extended physical indexes.
	if (!InstallRemotePlayerBitsetHook())
	{
		return;
	}

	MH_Initialize();
	// Creation Acknowledgement
	MH_CreateHook(hook::get_call(hook::get_pattern("E8 ? ? ? ? 40 8A FB 84 C0 74")), netObject__IsPlayerAcknowledged, (void**)&g_origNetobjIsPlayerAcknowledged);
	MH_CreateHook(hook::get_call(hook::get_pattern("E8 ? ? ? ? EB ? 47 85 0C 86")), netObject__setPlayerAcknowledged, (void**)&g_origNetObjectSetPlayerAcknowledged);
	// Removal
	MH_CreateHook(hook::get_call(hook::get_pattern("E8 ? ? ? ? 33 FF 84 C0 75 ? 8A 4B")), netObject__isPendingRemovalByPlayer, (void**)&g_origIsPendingRemovalByPlayer);
	MH_CreateHook(hook::get_call(hook::get_pattern("E8 ? ? ? ? EB ? 45 84 FF 74 ? 48 8D 4C 24")), netObject__setPendingRemovalByPlayer, (void**)&g_origSetPendingRemovalByPlayer);
	// Scope
	MH_CreateHook(hook::get_pattern("8B FB 49 8B CE 48 C1 EF", -93), netObject__setScopeState, (void**)&g_netObject__setScopeState);

	// Player targetting
	{
		auto location = hook::get_pattern("E8 ? ? ? ? 45 33 C9 84 C0 41 0F 94 C5");
		hook::set_call(&g_origCanBeTargetted, location);

		// Writing over the original call instruction has slightly less overhead then Minhook.
		hook::call(location, netObject__canBeTargetted);
		hook::call(hook::get_pattern("E8 ? ? ? ? 84 C0 0F 84 ? ? ? ? 48 8B 0D ? ? ? ? E8 ? ? ? ? 41 F6 46"), netObject__canBeTargetted);
		hook::call(hook::get_pattern("E8 ? ? ? ? 84 C0 0F 84 ? ? ? ? 8A 5C 24"), netObject__canBeTargetted);
	}

	MH_CreateHook(hook::get_pattern("84 C0 74 ? 4C 8B C7 40 0F B6 C5", -0x47), netObject__setCanBeTargetted, (void**)&g_origSetCanBeTargetted);

	MH_EnableHook(MH_ALL_HOOKS);
});
