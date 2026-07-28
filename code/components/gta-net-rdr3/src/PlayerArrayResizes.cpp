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

#include <udis86.h>
#include <netBitsets.h>

#include <array>
#include <limits>

static bool ReadEncodedValue(const uint8_t* address, uint8_t dataSize, int64_t* value)
{
	if (!address || !value)
	{
		return false;
	}

	switch (dataSize)
	{
		case 1:
			*value = *reinterpret_cast<const int8_t*>(address);
			return true;
		case 2:
		{
			int16_t encodedValue;
			memcpy(&encodedValue, address, sizeof(encodedValue));
			*value = encodedValue;
			return true;
		}
		case 4:
		{
			int32_t encodedValue;
			memcpy(&encodedValue, address, sizeof(encodedValue));
			*value = encodedValue;
			return true;
		}
		case 8:
		{
			int64_t encodedValue;
			memcpy(&encodedValue, address, sizeof(encodedValue));
			*value = encodedValue;
			return true;
		}
	}

	return false;
}

static size_t GetDisplacementOffset(const ud_t& ud, int64_t expectedValue, uint8_t dataSize, bool* ambiguous)
{
	if (ambiguous)
	{
		*ambiguous = false;
	}

	const uint8_t* instruction = ud_insn_ptr(&ud);
	const size_t instructionLength = ud_insn_len(&ud);
	if (!instruction || instructionLength == 0 || dataSize == 0 || dataSize > instructionLength)
	{
		return SIZE_MAX;
	}

	size_t foundOffset = SIZE_MAX;
	for (size_t offset = 0; offset + dataSize <= instructionLength; ++offset)
	{
		int64_t encodedValue;
		if (!ReadEncodedValue(instruction + offset, dataSize, &encodedValue))
		{
			return SIZE_MAX;
		}

		if (encodedValue != expectedValue)
		{
			continue;
		}

		if (foundOffset != SIZE_MAX)
		{
			if (ambiguous)
			{
				*ambiguous = true;
			}

			return SIZE_MAX;
		}

		foundOffset = offset;
	}

	return foundOffset;
}

static bool GetOperandValue(const ud_operand* operand, int64_t* value, uint8_t* dataSize)
{
	if (!operand || !value || !dataSize)
	{
		return false;
	}

	uint16_t dataBits;
	if (operand->type == UD_OP_IMM)
	{
		dataBits = operand->size;
	}
	else if (operand->type == UD_OP_MEM)
	{
		dataBits = operand->offset;
	}
	else
	{
		return false;
	}

	if (dataBits == 0 || (dataBits % 8) != 0)
	{
		return false;
	}

	*dataSize = static_cast<uint8_t>(dataBits / 8);
	switch (*dataSize)
	{
		case 1:
			*value = operand->lval.sbyte;
			return true;
		case 2:
			*value = operand->lval.sword;
			return true;
		case 4:
			*value = operand->lval.sdword;
			return true;
		case 8:
			*value = operand->lval.sqword;
			return true;
	}

	return false;
}

static bool FitsEncodedWidth(int64_t value, uint8_t dataSize)
{
	switch (dataSize)
	{
		case 1:
			return value >= std::numeric_limits<int8_t>::min() && value <= std::numeric_limits<int8_t>::max();
		case 2:
			return value >= std::numeric_limits<int16_t>::min() && value <= std::numeric_limits<int16_t>::max();
		case 4:
			return value >= std::numeric_limits<int32_t>::min() && value <= std::numeric_limits<int32_t>::max();
		case 8:
			return true;
	}

	return false;
}

static int GetGeneralPurposeRegisterIndex(enum ud_type reg)
{
	if (reg >= UD_R_RAX && reg <= UD_R_R15)
	{
		return reg - UD_R_RAX;
	}

	if (reg >= UD_R_EAX && reg <= UD_R_R15D)
	{
		return reg - UD_R_EAX;
	}

	if (reg >= UD_R_AX && reg <= UD_R_R15W)
	{
		return reg - UD_R_AX;
	}

	if (reg >= UD_R_AL && reg <= UD_R_BL)
	{
		return reg - UD_R_AL;
	}

	if (reg >= UD_R_AH && reg <= UD_R_BH)
	{
		return reg - UD_R_AH;
	}

	if (reg >= UD_R_SPL && reg <= UD_R_DIL)
	{
		return 4 + (reg - UD_R_SPL);
	}

	if (reg >= UD_R_R8B && reg <= UD_R_R15B)
	{
		return 8 + (reg - UD_R_R8B);
	}

	return -1;
}

static bool IsSameGeneralPurposeRegister(enum ud_type left, enum ud_type right)
{
	const int leftIndex = GetGeneralPurposeRegisterIndex(left);
	return leftIndex >= 0 && leftIndex == GetGeneralPurposeRegisterIndex(right);
}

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

struct StackResizes
{
	int oldStackSize;
	int newStackSize;
};

enum class StackEditKind : uint8_t
{
	Allocation,
	Restoration,
	Relocation
};

struct StackEdit
{
	const uint8_t* address;
	uintptr_t instructionAddress;
	size_t instructionOffset;
	int64_t originalValue;
	int64_t newValue;
	uint8_t dataSize;
	StackEditKind kind;
};

template<size_t kMaxStackResizes>
struct StackPreflight
{
	std::array<StackEdit, kMaxStackResizes> edits{};
	size_t editCount = 0;
	size_t decodedInstructionCount = 0;
	size_t allocationCount = 0;
	size_t restorationCount = 0;
	size_t relocationCount = 0;
	int64_t oldFrameSize = -1;
	const char* refusalReason = nullptr;
};

template<size_t kMaxStackResizes>
static bool AddStackEdit(StackPreflight<kMaxStackResizes>* preflight, const ud_t& ud, int64_t originalValue, int64_t newValue, uint8_t dataSize, StackEditKind kind)
{
	static_assert(kMaxStackResizes > 1, "IncreaseFunctionStack edit capacity must leave room for overflow detection");

	if (!preflight)
	{
		return false;
	}

	// A saturated plan is treated as ambiguous, so keep one slot unused.
	if (preflight->editCount + 1 >= kMaxStackResizes)
	{
		preflight->refusalReason = "edit list reached capacity";
		return false;
	}

	if (!FitsEncodedWidth(newValue, dataSize))
	{
		preflight->refusalReason = "replacement would overflow or truncate its destination width";
		return false;
	}

	bool ambiguous = false;
	const size_t instructionOffset = GetDisplacementOffset(ud, originalValue, dataSize, &ambiguous);
	if (instructionOffset == SIZE_MAX)
	{
		preflight->refusalReason = ambiguous
			? "instruction encoding is ambiguous"
			: "instruction operand offset calculation returned SIZE_MAX";
		return false;
	}

	const uint8_t* instruction = ud_insn_ptr(&ud);
	const size_t instructionLength = ud_insn_len(&ud);
	if (instructionOffset > instructionLength || dataSize > instructionLength - instructionOffset)
	{
		preflight->refusalReason = "instruction operand exceeds the decoded instruction";
		return false;
	}

	int64_t encodedValue;
	if (!ReadEncodedValue(instruction + instructionOffset, dataSize, &encodedValue) || encodedValue != originalValue)
	{
		preflight->refusalReason = "original immediate or displacement does not match the expected value";
		return false;
	}

	const uintptr_t instructionAddress = static_cast<uintptr_t>(ud_insn_off(&ud));
	if (instructionAddress > std::numeric_limits<uintptr_t>::max() - instructionOffset)
	{
		preflight->refusalReason = "edit address calculation overflowed";
		return false;
	}

	const uintptr_t editStart = instructionAddress + instructionOffset;
	const uintptr_t editEnd = editStart + dataSize;
	if (editEnd < editStart)
	{
		preflight->refusalReason = "edit address calculation overflowed";
		return false;
	}

	for (size_t i = 0; i < preflight->editCount; ++i)
	{
		const StackEdit& existing = preflight->edits[i];
		const uintptr_t existingStart = existing.instructionAddress + existing.instructionOffset;
		const uintptr_t existingEnd = existingStart + existing.dataSize;
		if (editStart < existingEnd && existingStart < editEnd)
		{
			preflight->refusalReason = "proposed edits overlap or are ambiguous";
			return false;
		}
	}

	preflight->edits[preflight->editCount++] = {
		instruction + instructionOffset,
		instructionAddress,
		instructionOffset,
		originalValue,
		newValue,
		dataSize,
		kind
	};

	return true;
}

static const StackResizes* FindStackResize(std::initializer_list<StackResizes> list, int64_t oldStackSize, bool* ambiguous)
{
	if (ambiguous)
	{
		*ambiguous = false;
	}

	const StackResizes* match = nullptr;
	for (const StackResizes& resize : list)
	{
		if (resize.oldStackSize != oldStackSize)
		{
			continue;
		}

		if (match)
		{
			if (ambiguous)
			{
				*ambiguous = true;
			}

			return nullptr;
		}

		match = &resize;
	}

	return match;
}

template<int NewStackSize, int kMaxInstructions, size_t kMaxStackResizes>
static StackPreflight<kMaxStackResizes> DiscoverFunctionStackEdits(
	uintptr_t targetAddress,
	const uint8_t* code,
	size_t codeSize,
	std::initializer_list<StackResizes> list)
{
	static_assert(NewStackSize > 0, "IncreaseFunctionStack requires a positive frame size");
	static_assert(kMaxInstructions > 0, "IncreaseFunctionStack requires a positive instruction limit");

	StackPreflight<kMaxStackResizes> preflight;
	if (!code || codeSize == 0)
	{
		preflight.refusalReason = "disassembly input is empty";
		return preflight;
	}

	for (auto resize = list.begin(); resize != list.end(); ++resize)
	{
		if (resize->oldStackSize < 0 || resize->newStackSize < 0)
		{
			preflight.refusalReason = "relocation mapping contains an unsupported value";
			return preflight;
		}

		for (auto other = resize + 1; other != list.end(); ++other)
		{
			if (resize->oldStackSize == other->oldStackSize)
			{
				preflight.refusalReason = "relocation mapping is ambiguous";
				return preflight;
			}
		}
	}

	ud_t ud;
	ud_init(&ud);
	ud_set_mode(&ud, 64);
	ud_set_pc(&ud, targetAddress);
	ud_set_input_buffer(&ud, code, codeSize);

	bool reachedReturn = false;
	enum ud_type pendingRestorationRegister = UD_NONE;
	for (int instructionIndex = 0; instructionIndex < kMaxInstructions; ++instructionIndex)
	{
		if (!ud_disassemble(&ud))
		{
			preflight.refusalReason = "disassembly ended before the function boundary";
			break;
		}

		++preflight.decodedInstructionCount;
		const ud_mnemonic_code mnemonic = ud_insn_mnemonic(&ud);
		if (mnemonic == UD_Iinvalid)
		{
			preflight.refusalReason = "disassembly produced an invalid instruction";
			break;
		}

		if (mnemonic == UD_Iret || mnemonic == UD_Iretf)
		{
			reachedReturn = true;
			break;
		}

		const ud_operand* op0 = ud_insn_opr(&ud, 0);
		const ud_operand* op1 = ud_insn_opr(&ud, 1);
		const bool completesIndirectRestoration =
			pendingRestorationRegister != UD_NONE &&
			mnemonic == UD_Imov &&
			op0 &&
			op1 &&
			op0->type == UD_OP_REG &&
			op0->base == UD_R_RSP &&
			op1->type == UD_OP_REG &&
			op1->base == pendingRestorationRegister;

		if (completesIndirectRestoration)
		{
			++preflight.restorationCount;
			pendingRestorationRegister = UD_NONE;
			continue;
		}

		if (pendingRestorationRegister != UD_NONE)
		{
			for (unsigned int operandIndex = 0; operandIndex < 4; ++operandIndex)
			{
				const ud_operand* operand = ud_insn_opr(&ud, operandIndex);
				if (operand && operand->type == UD_OP_REG && IsSameGeneralPurposeRegister(operand->base, pendingRestorationRegister))
				{
					preflight.refusalReason = "indirect stack restoration register is reused before restoring RSP";
					break;
				}
			}

			if (preflight.refusalReason)
			{
				break;
			}
		}

		if (mnemonic == UD_Imov && op0 && op0->type == UD_OP_REG && op0->base == UD_R_RSP)
		{
			preflight.refusalReason = "stack pointer write does not complete the discovered restoration";
			break;
		}

		const bool adjustsStackPointer =
			op0 &&
			op1 &&
			op0->type == UD_OP_REG &&
			op0->base == UD_R_RSP &&
			op1->type == UD_OP_IMM &&
			(mnemonic == UD_Isub || mnemonic == UD_Iadd);

		if (adjustsStackPointer)
		{
			int64_t operandValue;
			uint8_t operandSize;
			if (!GetOperandValue(op1, &operandValue, &operandSize))
			{
				preflight.refusalReason = "stack immediate has an unsupported operand or data size";
				break;
			}

			if (mnemonic == UD_Isub)
			{
				++preflight.allocationCount;
				if (preflight.allocationCount != 1 || preflight.oldFrameSize != -1)
				{
					preflight.refusalReason = "stack allocation count is unexpected";
					break;
				}

				if (operandValue <= 0)
				{
					preflight.refusalReason = "stack allocation has an unsupported value";
					break;
				}

				preflight.oldFrameSize = operandValue;
				if (!AddStackEdit(&preflight, ud, operandValue, NewStackSize, operandSize, StackEditKind::Allocation))
				{
					break;
				}
			}
			else
			{
				++preflight.restorationCount;
				if (preflight.oldFrameSize == -1)
				{
					preflight.refusalReason = "stack restoration precedes the stack allocation";
					break;
				}

				if (operandValue != preflight.oldFrameSize)
				{
					preflight.refusalReason = "stack restoration does not match the allocation";
					break;
				}

				if (preflight.restorationCount != 1)
				{
					preflight.refusalReason = "stack restoration count is unexpected";
					break;
				}

				if (!AddStackEdit(&preflight, ud, operandValue, NewStackSize, operandSize, StackEditKind::Restoration))
				{
					break;
				}
			}

			continue;
		}

		const bool stackFrameLea =
			mnemonic == UD_Ilea &&
			op0 &&
			op1 &&
			op0->type == UD_OP_REG &&
			op1->type == UD_OP_MEM &&
			op1->base == UD_R_RSP;

		if (stackFrameLea)
		{
			int64_t operandValue;
			uint8_t operandSize;
			if (!GetOperandValue(op1, &operandValue, &operandSize))
			{
				preflight.refusalReason = "stack displacement has an unsupported operand or data size";
				break;
			}

			if (op0->base == UD_R_RSP && preflight.oldFrameSize == -1)
			{
				preflight.refusalReason = "stack restoration precedes the stack allocation";
				break;
			}

			if (op0->base == UD_R_RSP && operandValue != preflight.oldFrameSize)
			{
				preflight.refusalReason = "stack restoration does not match the allocation";
				break;
			}

			if (preflight.oldFrameSize != -1 && operandValue == preflight.oldFrameSize)
			{
				if (preflight.restorationCount != 0 || pendingRestorationRegister != UD_NONE)
				{
					preflight.refusalReason = "stack restoration count is unexpected or ambiguous";
					break;
				}

				if (!AddStackEdit(&preflight, ud, operandValue, NewStackSize, operandSize, StackEditKind::Restoration))
				{
					break;
				}

				if (op0->base == UD_R_RSP)
				{
					++preflight.restorationCount;
				}
				else
				{
					pendingRestorationRegister = op0->base;
				}

				continue;
			}
		}

		if (preflight.oldFrameSize == -1 || list.size() == 0)
		{
			continue;
		}

		for (unsigned int operandIndex = 0; operandIndex < 4; ++operandIndex)
		{
			const ud_operand* operand = ud_insn_opr(&ud, operandIndex);
			if (!operand || operand->type != UD_OP_MEM || operand->base != UD_R_RSP || operand->offset == 0)
			{
				continue;
			}

			int64_t operandValue;
			uint8_t operandSize;
			if (!GetOperandValue(operand, &operandValue, &operandSize))
			{
				preflight.refusalReason = "stack displacement has an unsupported operand or data size";
				break;
			}

			bool ambiguousResize = false;
			const StackResizes* resize = FindStackResize(list, operandValue, &ambiguousResize);
			if (ambiguousResize)
			{
				preflight.refusalReason = "relocation mapping is ambiguous";
				break;
			}

			if (!resize)
			{
				continue;
			}

			if (!AddStackEdit(&preflight, ud, operandValue, resize->newStackSize, operandSize, StackEditKind::Relocation))
			{
				break;
			}

			++preflight.relocationCount;
		}

		if (preflight.refusalReason)
		{
			break;
		}
	}

	if (!preflight.refusalReason && !reachedReturn)
	{
		preflight.refusalReason =
			(preflight.decodedInstructionCount >= static_cast<size_t>(kMaxInstructions))
			? "disassembly exceeded the intended function boundary"
			: "disassembly is incomplete";
	}

	if (!preflight.refusalReason && preflight.oldFrameSize == -1)
	{
		preflight.refusalReason = "stack allocation edit is missing";
	}

	if (!preflight.refusalReason && pendingRestorationRegister != UD_NONE)
	{
		preflight.refusalReason = "indirect stack restoration is incomplete";
	}

	if (!preflight.refusalReason && preflight.allocationCount != 1)
	{
		preflight.refusalReason = "stack allocation count is unexpected";
	}

	if (!preflight.refusalReason && preflight.restorationCount == 0)
	{
		preflight.refusalReason = "required stack restoration edit is missing";
	}

	if (!preflight.refusalReason && preflight.restorationCount != 1)
	{
		preflight.refusalReason = "stack restoration count is unexpected";
	}

	if (!preflight.refusalReason)
	{
		for (const StackResizes& resize : list)
		{
			bool found = false;
			for (size_t editIndex = 0; editIndex < preflight.editCount; ++editIndex)
			{
				const StackEdit& edit = preflight.edits[editIndex];
				if (edit.kind == StackEditKind::Relocation && edit.originalValue == resize.oldStackSize && edit.newValue == resize.newStackSize)
				{
					found = true;
					break;
				}
			}

			if (!found)
			{
				preflight.refusalReason = "required stack relocation edit is missing";
				break;
			}
		}
	}

	return preflight;
}

template<size_t kMaxStackResizes>
static bool RevalidateStackEdits(StackPreflight<kMaxStackResizes>* preflight)
{
	for (size_t i = 0; i < preflight->editCount; ++i)
	{
		const StackEdit& edit = preflight->edits[i];
		int64_t encodedValue;
		if (!ReadEncodedValue(edit.address, edit.dataSize, &encodedValue) || encodedValue != edit.originalValue)
		{
			preflight->refusalReason = "original immediate or displacement changed before application";
			return false;
		}
	}

	return true;
}

static void ApplyStackEdit(const StackEdit& edit)
{
	switch (edit.dataSize)
	{
		case 1:
			hook::put<uint8_t>(const_cast<uint8_t*>(edit.address), static_cast<uint8_t>(edit.newValue));
			break;
		case 2:
			hook::put<uint16_t>(reinterpret_cast<uint16_t*>(const_cast<uint8_t*>(edit.address)), static_cast<uint16_t>(edit.newValue));
			break;
		case 4:
			hook::put<uint32_t>(reinterpret_cast<uint32_t*>(const_cast<uint8_t*>(edit.address)), static_cast<uint32_t>(edit.newValue));
			break;
		case 8:
			hook::put<uint64_t>(reinterpret_cast<uint64_t*>(const_cast<uint8_t*>(edit.address)), static_cast<uint64_t>(edit.newValue));
			break;
	}
}

template<int NewStackSize, int kMaxInstructions = 2048, int kMaxStackResizes = 128>
void IncreaseFunctionStack(const char* label, void* address, std::initializer_list<StackResizes> list)
{
	static_assert(kMaxStackResizes > 1, "IncreaseFunctionStack edit capacity must leave room for overflow detection");
	static_assert(static_cast<size_t>(kMaxInstructions) <= std::numeric_limits<size_t>::max() / 15, "IncreaseFunctionStack decode window overflows size_t");

	size_t codeSize = 0;
	uintptr_t targetRva = std::numeric_limits<uintptr_t>::max();
	MEMORY_BASIC_INFORMATION memoryInfo{};
	if (address &&
		VirtualQuery(address, &memoryInfo, sizeof(memoryInfo)) == sizeof(memoryInfo) &&
		memoryInfo.State == MEM_COMMIT &&
		!(memoryInfo.Protect & (PAGE_GUARD | PAGE_NOACCESS)) &&
		IsExecutableMemoryProtection(memoryInfo.Protect))
	{
		const uintptr_t targetAddress = reinterpret_cast<uintptr_t>(address);
		const uintptr_t regionBase = reinterpret_cast<uintptr_t>(memoryInfo.BaseAddress);
		const uintptr_t allocationBase = reinterpret_cast<uintptr_t>(memoryInfo.AllocationBase);
		if (targetAddress >= regionBase &&
			targetAddress >= allocationBase &&
			memoryInfo.RegionSize <= std::numeric_limits<uintptr_t>::max() - regionBase)
		{
			const uintptr_t regionEnd = regionBase + memoryInfo.RegionSize;
			if (targetAddress < regionEnd)
			{
				targetRva = targetAddress - allocationBase;
				const size_t availableBytes = static_cast<size_t>(regionEnd - targetAddress);
				const size_t maximumDecodeBytes = static_cast<size_t>(kMaxInstructions) * 15;
				codeSize = (std::min)(availableBytes, maximumDecodeBytes);
			}
		}
	}

	auto preflight = DiscoverFunctionStackEdits<NewStackSize, kMaxInstructions, static_cast<size_t>(kMaxStackResizes)>(
		reinterpret_cast<uintptr_t>(address),
		reinterpret_cast<const uint8_t*>(address),
		codeSize,
		list);

	if (codeSize == 0)
	{
		preflight.refusalReason = "target is not in a committed executable memory region";
	}

	if (!preflight.refusalReason)
	{
		RevalidateStackEdits(&preflight);
	}

	trace(
		"IncreaseFunctionStack preflight: label=%s targetRva=0x%llx oldFrame=0x%llx newFrame=0x%x decoded=%zu edits=%zu allocations=%zu restorations=%zu relocations=%zu result=%s\n",
		label,
		static_cast<unsigned long long>(targetRva),
		preflight.oldFrameSize,
		NewStackSize,
		preflight.decodedInstructionCount,
		preflight.editCount,
		preflight.allocationCount,
		preflight.restorationCount,
		preflight.relocationCount,
		preflight.refusalReason ? preflight.refusalReason : "validated");

	if (preflight.refusalReason)
	{
		FatalError("IncreaseFunctionStack preflight refused for %s at RVA 0x%llx: %s", label, static_cast<unsigned long long>(targetRva), preflight.refusalReason);
		return;
	}

	for (size_t editIndex = 0; editIndex < preflight.editCount; ++editIndex)
	{
		ApplyStackEdit(preflight.edits[editIndex]);
	}
}

#ifdef _DEBUG
static void RunIncreaseFunctionStackNegativePreflightTest()
{
	uint8_t fixture[] = {
		0x48, 0x83, 0xEC, 0x20, // sub rsp, 0x20
		0x48, 0x83, 0xC4, 0x20, // add rsp, 0x20
		0xC3                    // ret
	};

	// Perturb the expected restoration immediate before discovery.
	fixture[7] = 0x28;
	uint8_t fixtureBeforePreflight[sizeof(fixture)];
	memcpy(fixtureBeforePreflight, fixture, sizeof(fixture));

	auto preflight = DiscoverFunctionStackEdits<0x30, 16, 8>(
		reinterpret_cast<uintptr_t>(fixture),
		fixture,
		sizeof(fixture),
		{});

	const bool refusedForMismatch =
		preflight.refusalReason &&
		strcmp(preflight.refusalReason, "stack restoration does not match the allocation") == 0;
	const bool fixtureUnchanged = memcmp(fixture, fixtureBeforePreflight, sizeof(fixture)) == 0;

	trace(
		"IncreaseFunctionStack negative preflight: label=restoration-immediate-mismatch result=%s unchanged=%s\n",
		preflight.refusalReason ? preflight.refusalReason : "unexpectedly validated",
		fixtureUnchanged ? "true" : "false");

	if (!refusedForMismatch || !fixtureUnchanged)
	{
		FatalError("IncreaseFunctionStack negative preflight test failed for restoration-immediate-mismatch (reason=%s, unchanged=%s)",
			preflight.refusalReason ? preflight.refusalReason : "unexpectedly validated",
			fixtureUnchanged ? "true" : "false");
	}
}
#endif

static const uint8_t kMaxPlayers = 128;

namespace rage
{
	using Vec3V = DirectX::XMVECTOR;
}

extern rage::atPlayerBitsets g_playerFocusPositionUpdateBitset;
alignas(16) rage::Vec3V g_playerFocusPositions[kMaxPlayers + 1];

extern ICoreGameInit* icgi;
extern CNetGamePlayer* g_players[256];
extern CNetGamePlayer* g_playerListRemote[256];
extern int g_playerListCountRemote;

template<bool Onesync, bool Legacy>
static bool Return()
{
	return icgi->OneSyncEnabled ? Onesync : Legacy;
}

struct PatternPair
{
	std::string_view pattern;
	int offset;
	int operand_remaining = 4;
};

struct PatternClampPair
{
	std::string_view pattern;
	int offset;
	bool clamp;
};

static void RelocateRelative(void* base, std::initializer_list<PatternPair> list, int intendedEntries = -1)
{
	void* oldAddress = nullptr;

	if (intendedEntries >= 0 && list.size() != intendedEntries)
	{
		__debugbreak();
		return;
	}


	for (auto& entry : list)
	{
		auto location = hook::get_pattern<int32_t>(entry.pattern, entry.offset);

		if (!oldAddress)
		{
			oldAddress = hook::get_address<void*>(location, 0, entry.operand_remaining);
		}

		auto curTarget = hook::get_address<void*>(location, 0, entry.operand_remaining);
		assert(curTarget == oldAddress);

		hook::put<int32_t>(location, (intptr_t)base - (intptr_t)location - entry.operand_remaining);
	}
}

struct PatternPatchPair
{
	std::string_view pattern;
	int offset;
	int intendedValue;
	int newValue;
};

template<class T>
static void PatchValue(std::initializer_list<PatternPatchPair> list)
{
	for (auto& entry : list)
	{
		auto location = hook::pattern(entry.pattern).count(1).get(0).get<T>(entry.offset);
		auto origVal = *location;
		assert(origVal == entry.intendedValue);
		hook::put<T>(location, entry.newValue);
	}
}

static hook::cdecl_stub<rage::Vec3V*(rage::Vec3V*, CNetGamePlayer*, char*)> _getNetPlayerFocusPosition([]()
{
	return hook::get_pattern("41 22 C2 41 3A C1 0F 93 C0", -0x74);
});

static void (*g_origUpdatePlayerFocusPosition)(void*, CNetGamePlayer*);
static DirectX::XMVECTOR* (*g_origGetNetPlayerRelevancePosition)(DirectX::XMVECTOR* position, CNetGamePlayer* player, void* unk);
namespace rage
{
void UpdatePlayerFocusPosition(void* objMgr, CNetGamePlayer* player)
{
	if (!icgi->OneSyncEnabled)
	{
		return g_origUpdatePlayerFocusPosition(objMgr, player);
	}

	uint8_t playerIndex = player->physicalPlayerIndex();
	bool isRemote = playerIndex == 31;

	// Find the players index if remote.
	if (isRemote)
	{
		for (int i = 0; i < 256; i++)
		{
			if (g_players[i] == player)
			{
				playerIndex = i;
				break;
			}
		}
	}

	if (playerIndex > kMaxPlayers)
	{
		return;
	}

	DirectX::XMVECTOR position;
	char outFlag = 0;
	DirectX::XMVECTOR* outPosition = _getNetPlayerFocusPosition(&position, player, &outFlag);

	g_playerFocusPositions[playerIndex] = *outPosition;
	if (outFlag != 0)
	{
		g_playerFocusPositionUpdateBitset.SetValue(playerIndex);
	}
}

DirectX::XMVECTOR* GetPlayerFocusPosition(DirectX::XMVECTOR* position, CNetGamePlayer* player, uint8_t* unk)
{
	if (!icgi->OneSyncEnabled)
	{
		return g_origGetNetPlayerRelevancePosition(position, player, unk);
	}
	 
	bool isRemote = player->physicalPlayerIndex() == 31;
	uint8_t playerIndex = player->physicalPlayerIndex();

	// Find the players index if remote.
	if (isRemote)
	{
		for (int i = 0; i < 256; i++)
		{
			if (g_players[i] == player)
			{
				playerIndex = i;
				break;
			}
		}
	}

	if (playerIndex > kMaxPlayers)
	{
		return nullptr;
	}

	if (unk)
	{
		*unk = g_playerFocusPositionUpdateBitset.IsSet(playerIndex);
	}

	*position = g_playerFocusPositions[playerIndex];
	return position;
}
}

static hook::cdecl_stub<void*(CNetGamePlayer*)> getPlayerPedForNetPlayer([]()
{
	return hook::get_call(hook::get_pattern("48 8B CD 0F 11 06 48 8B D8 E8", -8));
});

static hook::cdecl_stub<void*(CNetGamePlayer*, int32_t*, bool*, float*)> _isUsingScopedWeapon([]()
{
	return hook::get_call(hook::get_pattern("E8 ? ? ? ? 80 A7 ? ? ? ? ? 8A 54 24"));
});

static float VectorDistance(rage::Vec3V a, rage::Vec3V b)
{
	rage::Vec3V delta = DirectX::XMVectorSubtract(a, b);
	float dis = DirectX::XMVectorGetX(DirectX::XMVector3Length(delta));
	return dis;
}

static int (*g_origGetPlayersNearPoint)(rage::Vec3V* point, uint32_t unkIndex, void* outIndex, CNetGamePlayer* outArray[32], bool unkVal, float range, bool sorted);
static int GetPlayersNearPoint(rage::Vec3V* point, uint32_t unkIndex, void* outIndex, CNetGamePlayer* outArray[32], bool unkVal, float range, bool sorted)
{
	if (!icgi->OneSyncEnabled)
	{
		return g_origGetPlayersNearPoint(point, unkIndex, outIndex, outArray, range, range, sorted);
	}

	CNetGamePlayer* tempArray[kMaxPlayers + 1]{};

	int idx = 0;

	auto playerList = g_playerListRemote;
	for (int i = 0; i < g_playerListCountRemote; i++)
	{
		auto player = playerList[i];

		if (player && getPlayerPedForNetPlayer(player))
		{
			rage::Vec3V vectorPos;

			if (range >= 100000000.0f || VectorDistance(*point, *GetPlayerFocusPosition(&vectorPos, player, nullptr)) < range)
			{
				tempArray[idx] = player;
				idx++;
			}
		}
	}

	if (sorted)
	{
		std::sort(tempArray, tempArray + idx, [point](CNetGamePlayer* a1, CNetGamePlayer* a2)
		{
			rage::Vec3V vectorPos1;
			rage::Vec3V vectorPos2;

			float d1 = VectorDistance(*point, *GetPlayerFocusPosition(&vectorPos1, a1, nullptr));
			float d2 = VectorDistance(*point, *GetPlayerFocusPosition(&vectorPos2, a2, nullptr));

			return (d1 < d2);
		});
	}

	idx = std::min(idx, 32);
	unkIndex = idx;
	std::copy(tempArray, tempArray + idx, outArray);

	return idx;
}

uint32_t g_playerInteriorHandles[kMaxPlayers + 1] = {};

static void (*g_origNetworkObjectMgr__UpdateBitsets)(void*);
static void CNetworkObjectMgr__UpdateBitsets(void* networkMgr)
{
	if (!icgi->OneSyncEnabled)
	{
		return g_origNetworkObjectMgr__UpdateBitsets(networkMgr);
	}

	g_playerFocusPositionUpdateBitset.Clear();

	for (auto& player : g_players)
	{
		if (!player)
		{
			continue;
		}

		// also updates player focus bitset.
		rage::UpdatePlayerFocusPosition(networkMgr, player);

		hook::FlexStruct* playerPed = reinterpret_cast<hook::FlexStruct*>(getPlayerPedForNetPlayer(player));
		if (!playerPed)
		{
			continue;
		}

		hook::FlexStruct* netObj = playerPed->At<hook::FlexStruct*>(0xE0);
		if (!netObj)
		{
			g_playerInteriorHandles[player->physicalPlayerIndex()] = 0;
			continue;
		}

		//TODO: replace other locations this is accessed.
		g_playerInteriorHandles[player->physicalPlayerIndex()] = netObj->At<int32_t>(0x218);
	}
}

static uint8_t (*g_origunkNetworkObjectMgr__AccessObjects)();
static uint8_t unkNetworkObjectMgr__AccessObjects()
{
	if (!icgi->OneSyncEnabled)
	{
		return g_origunkNetworkObjectMgr__AccessObjects();
	}

	return 0;
}

static void (*g_unkRemoteBroadcast)(void*, __int64);
static void unkRemoteBroadcast(void* a1, __int64 a2)
{
	if (!icgi->OneSyncEnabled)
	{
		return g_unkRemoteBroadcast(a1, a2);
	}
}

static uint32_t*(*g_unkPlayerFootstepBitset)(void*, uint32_t*);
static uint32_t* _unkPlayerFootstepBitset(void* self, uint32_t* oldBitset)
{
	// a single uint32_t bitset is passed to this function and is used to set player indexes as flags.
	// This causes issues if we want to go above a playerIndex of 32.
	// In all cases the bitset above is only used for this function. So we can allocate our own bitset here
	// and pass that into the original function restoring behaviour
	uint32_t bitset[(kMaxPlayers / 32) + 1] = {};
	return g_unkPlayerFootstepBitset(self, bitset);
}

static void* (*g_sub_1422B40D4)(void*, uint32_t*, uint32_t*, uint32_t*);
static void* sub_1422B40D4(void* a1, uint32_t* oldBitset, uint32_t* unk, uint32_t* unk2)
{
	// a single uint32_t bitset is passed to this function and is used to set player indexes as flags.
	// This causes issues if we want to go above a playerIndex of 32.
	// In all cases the bitset above is only used for this function. So we can allocate our own bitset here
	// and pass that into the original function restoring behaviour
	uint32_t bitset[(kMaxPlayers / 32) + 1] = {};
	return g_sub_1422B40D4(a1, bitset, unk, unk2);
}

static void* (*g_unkP2PObjectInit)(void*);
static void* unkP2PObjectInit(void* objectMgr)
{
	if (!icgi->OneSyncEnabled)
	{
		return g_unkP2PObjectInit(objectMgr);
	}
	return nullptr;
}

static int* sub_1424(void* a1, int* a2, void* a3, bool a4)
{
	*a2 = 0;
	return a2;
}

static unsigned long (*g_netArrayManager__Update)(void*);
static unsigned long netArrayManager__Update(void* a1)
{
	if (!icgi->OneSyncEnabled)
	{
		return g_netArrayManager__Update(a1);
	}
	return 0;
}

static void* (*g_unkBandwidthTelemetry)(void*, int);
static void* unkBandwidthTelemetry(void* bandwidthMgr, int a2)
{
	if (!icgi->OneSyncEnabled)
	{
		return g_unkBandwidthTelemetry(bandwidthMgr, a2);
	}

	return nullptr;
}

void** g_cachedPlayerArray;

// This function is protected with arxan and is self-healed
static uint32_t GetPlayerFastInstanceState(uint8_t playerIndex)
{
	if (playerIndex < kMaxPlayers + 1)
	{
		hook::FlexStruct* player = reinterpret_cast<hook::FlexStruct*>(g_cachedPlayerArray[playerIndex]);
		if (player)
		{
			return player->At<uint32_t>(0x4);
		}
	}

	return 0;
}

static uint16_t* g_localPlayerInstanceId;
static uint16_t GetPlayerFastInstanceId(uint8_t playerIndex)
{
	if (playerIndex < kMaxPlayers + 1)
	{
		if (playerIndex == rage::GetLocalPlayer()->physicalPlayerIndex())
		{
			return *g_localPlayerInstanceId;
		}

		hook::FlexStruct* player = reinterpret_cast<hook::FlexStruct*>(g_cachedPlayerArray[playerIndex]);
		if (player)
		{
			return player->At<uint16_t>(0x2);
		}
	}
	return 0x100;
}

//TODO: We really, really need a shared file for this. It's starting to get duplicated
template<int instrLen = 7, int instrOffset = 3>
static void PatchRelativeLocation(uintptr_t address, uintptr_t newLocation)
{
	uint8_t* instructions = reinterpret_cast<uint8_t*>(address);
	uintptr_t instrNext = address + instrLen;
	int32_t newDisp = (int32_t)((int64_t)newLocation - (int64_t)instrNext);
	hook::put<int32_t>(instructions + instrOffset, newDisp);
}

static HookFunction hookFunction([]()
{
	// Expand Player Damage Array to support more players
	{
		constexpr size_t kDamageArraySize = sizeof(uint32_t) * (static_cast<size_t>(kMaxPlayers) + 1);
		uint32_t* damageArrayReplacement = (uint32_t*)hook::AllocateStubMemory(kDamageArraySize);
		memset(damageArrayReplacement, 0, kDamageArraySize);

		RelocateRelative((void*)damageArrayReplacement, { 
			{ "48 8D 0D ? ? ? ? 44 21 35", 3 },
			{ "4C 8D 25 ? ? ? ? 41 83 3C B4", 3 },
			{ "48 8D 0D ? ? ? ? 85 DB 74", 3 },
			{ "48 8D 15 ? ? ? ? 8B 0C 82", 3 }
		});

		// Patch damage related comparisions
		PatchValue<uint8_t>({ 
			{"3C ? 73 ? 44 21 35", 1, 0x20, kMaxPlayers + 1},
		    {"80 F9 ? 73 ? 0F B6 D1 48 8D 0D", 2, 0x20, kMaxPlayers + 1 },
		    {"80 BB ? ? ? ? ? 73 ? 40 0F B6 C7", 6, 0x20, kMaxPlayers + 1 },
			//CWeaponDamageEvent::HandleReply
			{"40 80 FF ? 73 ? 40 38 3D", 3, 0x20, kMaxPlayers + 1},
			//CWeaponDamageEvent::_checkIfDead
			{ "80 3D ? ? ? ? ? 40 8A 68", 6, 0x20, kMaxPlayers + 1 },
		});
	}

	// Extend AnimScene handler array, as we need to support kMaxPlayers instead of just 32
	// Theres a few finicky bits in AnimScenes that need extra attention. 
	// It may be best to leave this until its patched in the future to work under onesync. 
#if 0
	{
		const size_t kPlayerEntriesSize = (static_cast<size_t>((kMaxPlayers + 1)) * 0x3200);
		const size_t kObjectEntriesSize = (static_cast<size_t>(1600) * 0x40);
		const size_t kStructSize = kPlayerEntriesSize + kObjectEntriesSize;
		void** animSceneArray = (void**)hook::AllocateStubMemory(kStructSize);

		RelocateRelative((void*)animSceneArray, {
			{ "48 8D 05 ? ? ? ? 48 03 D8 48 85 DB", 3},
			{ "48 8D 05 ? ? ? ? 48 03 C8 48 85 C9 74 ? 0F B7 47 ? 66 39 01 75 ? 80 79", 3 },
			{ "48 8D 05 ? ? ? ? 48 03 C8 48 85 C9 74 ? 41 0F B7 46 ? 66 39 01 75 ? 8A 41 ? 2C ? 3C", 3 },
			{ "48 8D 05 ? ? ? ? 48 03 C8 48 85 C9 74 ? 0F B7 43", 3 },
			{ "48 8D 05 ? ? ? ? 48 03 C8 48 85 C9 74 ? 41 0F B7 46 ? 66 39 01 75 ? 8A 41 ? 2C ? 75", 3 },
			{ "48 8D 05 ? ? ? ? 48 03 C8 48 85 C9 74 ? 0F B7 46 ? 66 39 01 75 ? 8A 41", 3 },
			{ "48 8D 05 ? ? ? ? 8B D3 48 03 C8 48 85 C9 74 ? 41 0F B7 46", 3 },
			{ "48 8D 05 ? ? ? ? 48 03 C8 48 85 C9 74 ? 0F B7 47 ? 66 39 01 75 ? 8A 41", 3 },
            { "48 8D 05 ? ? ? ? 48 03 C8 48 85 C9 74 ? 0F B7 46 ? 66 39 01 75 ? 8B D5", 3 },
			{ "48 8D 35 ? ? ? ? 33 C9 E8", 3 },
			{ "48 8D 1D ? ? ? ? 8B F5", 3 },
			{ "48 8D 15 ? ? ? ? 48 69 C9 ? ? ? ? 44 8B CD", 3 },
			{ "48 8D 05 ? ? ? ? 48 03 C8 48 85 C9 74 ? 0F B7 47 ? 66 39 01 74", 3},
			{ "48 8D 05 ? ? ? ? 48 69 D1 ? ? ? ? 45 33 C0", 3 }
		});

		// struct
		// {
		//   char playerEntries[0x3200 * kMaxPlayers + 1];
		//   char objectEntries[0x40 * 1600];
		//}

		// Start of object entries
		PatchRelativeLocation((uintptr_t)hook::get_pattern("48 8D 0D ? ? ? ? BA ? ? ? ? 45 33 C0 66 44 89 41"), (uintptr_t)animSceneArray + kPlayerEntriesSize);
		PatchRelativeLocation((uintptr_t)hook::get_pattern("48 8D 1D ? ? ? ? 33 F6 48 FF CF 48 8D 5B ? 66 39 33"), (uintptr_t)animSceneArray + kStructSize);

		// Patch 8-bit registers
		PatchValue<uint8_t>({
			{ "40 80 FF ? 72 ? 40 8A C5", 3, 0x20, kMaxPlayers + 1 },
			{ "48 8D 05 ? ? ? ? 48 03 C8 48 85 C9 74 ? 0F B7 47 ? 66 39 01 75 ? 80 79", 48, 0x20, kMaxPlayers + 1 },
			{ "40 80 FF ? 72 ? 40 8A C6 EB ? 83 B8 ? ? ? ? ? 0F 9D C0", 3, 0x20, kMaxPlayers + 1 },
			{ "40 80 FF ? 72 ? 40 8A C6 EB ? F6 80", 3, 0x20, kMaxPlayers + 1 },
			{ "40 80 FF ? 72 ? 32 C0", 3, 0x20, kMaxPlayers + 1 },
			{ "40 80 FF ? 72 ? 40 8A C6 EB ? 83 B8 ? ? ? ? ? 7D", 3, 0x20, kMaxPlayers + 1 },
			{ "48 8D 05 ? ? ? ? 48 03 C8 48 85 C9 74 ? 0F B7 47 ? 66 39 01 75 ? 8A 41", 51, 0x20, kMaxPlayers + 1 },
			{ "80 FB ? 0F 82 ? ? ? ? B0", 2, 0x20, kMaxPlayers + 1 }
		});
	}
#endif

	// Extend AnimScene ArrayHandler array
#if 0
	{
		static size_t kPlayerArraySize = sizeof(void*) * (kMaxPlayers + 1);
		void** playerArrayHandler = (void**)hook::AllocateStubMemory(kPlayerArraySize);

		RelocateRelative((void*)playerArrayHandler, {
			{ "48 8D 3D ? ? ? ? BD ? ? ? ? 48 8D 35", 3 },
			{ "48 8D 3D ? ? ? ? 48 8B 3C C7 48 85 FF 75", 3 },
			{ "48 8D 1D ? ? ? ? 48 8B 33 48 85 F6 74 ? 48 8B 06", 3 }
		});

		// Patch 32-bit registers
		PatchValue<uint32_t>({
			{ "BD ? ? ? ? 48 8D 35 ? ? ? ? 33 C9", 1, 0x20, kMaxPlayers + 1 },
			{ "BD ? ? ? ? 48 8D 1D ? ? ? ? 8B F5", 1, 0x20, kMaxPlayers + 1 }
		});
	}
#endif

	// Expand Player Cache data
	{
		static size_t kCachedPlayerSize = sizeof(void*) * (kMaxPlayers + 1);
		g_cachedPlayerArray = (void**)hook::AllocateStubMemory(kCachedPlayerSize);
		memset(g_cachedPlayerArray, 0, kCachedPlayerSize);

		g_localPlayerInstanceId = hook::get_address<uint16_t*>(hook::get_pattern("66 89 05 ? ? ? ? B2", 2));

		RelocateRelative((void*)g_cachedPlayerArray, {
			{ "48 8D 0D ? ? ? ? 48 8B 0C C1 48 85 C9 74 ? 66 83 79", 3 },
			{ "48 8D 0D ? ? ? ? 48 8B F2 BD", 3 },
			{ "BD ? ? ? ? 8B C3 48 8D 0D", 10 },
			{ "0F B6 C3 48 8D 0D ? ? ? ? 48 8B 0C C1", 6 },
			{ "48 8D 0D ? ? ? ? 48 8B 0C ? 48 85 C9 74 ? 8B 41", 3},
			{ "48 8D 0D ? ? ? ? 48 8B 04 C1 8A 40", 3 },
			{ "4C 8D 0D ? ? ? ? 48 63 05 ? ? ? ? 48 8B C8", 3 },
			{ "48 8D 0D ? ? ? ? 88 15 ? ? ? ? 88 15 ? ? ? ? 88 15", 3 },
			{ "48 8D 0D ? ? ? ? 48 8B 0C C1 48 85 C9 74 ? 83 79", 3 },
			{ "48 8D 15 ? ? ? ? 48 8B 14 CA 48 85 D2 74 ? 39 72", 3 },
			{ "48 8D 0D ? ? ? ? 48 8B C3 48 8B 0C D9", 3 },
			{ "48 8D 0D ? ? ? ? 48 8B 0C C1 48 85 C9 74 ? 8A 41 ? EB", 3 },
			{ "48 8D 0D ? ? ? ? 48 8B 0C C1 48 85 C9 74 ? 40 88 79", 3 },
			{ "48 8D 15 ? ? ? ? 88 19", 3 },
			{ "48 8D 3D ? ? ? ? 48 8B 0C DF", 3 },
			{ "48 8D 0D ? ? ? ? 48 8B 0C C1 48 85 C9 74 ? 66 89 ?", 3 },
			{ "48 8D 1D ? ? ? ? 48 8B 1C C3 48 85 DB 74 ? 66 39 73", 3 },
			{ "48 8D 0D ? ? ? ? 48 8B 04 C1 40 88 78", 3 },
			{ "48 8D 0D ? ? ? ? 48 8B 0C C1 48 85 C9 74 ? 66 3B 59", 3 },
			{ "48 8D 15 ? ? ? ? 84 C9 75", 3 }
		}, 20);

		PatchValue<uint8_t>({
			// player cached getters
			{ "E8 ? ? ? ? 84 C0 74 ? 40 88 3D ? ? ? ? EB", 23, 0x20, kMaxPlayers + 1 },
			//{ "80 F9 ? 72 ? BA ? ? ? ? C7 44 24 ? ? ? ? ? 41 B9 ? ? ? ? 48 8D 0D ? ? ? ? 41 B8 ? ? ? ? E8 ? ? ? ? 84 C0 74 ? E8", 2, 0x20, kMaxPlayers + 1},
			//{ "83 F9 ? 7C ? BA ? ? ? ? C7 44 24 ? ? ? ? ? 41 B9 ? ? ? ? 48 8D 0D ? ? ? ? 41 B8 ? ? ? ? E8 ? ? ? ? 84 C0 74 ? 48 8D 0D ? ? ? ? 48 8B 0C D9", 2, 0x20, kMaxPlayers + 1},
			{ "80 FA ? 72 ? BA ? ? ? ? C7 44 24 ? ? ? ? ? 41 B9 ? ? ? ? 48 8D 0D ? ? ? ? 41 B8 ? ? ? ? E8 ? ? ? ? 84 C0 0F 84 ? ? ? ? 8A CB", 2, 0x20, kMaxPlayers + 1},
			{ "80 7B ? ? 72 ? BA ? ? ? ? C7 44 24 ? ? ? ? ? 41 B9 ? ? ? ? 48 8D 0D ? ? ? ? 41 B8 ? ? ? ? E8 ? ? ? ? 84 C0 74 ? 0F B6 43 ? 48 8D 0D", 3, 0x20, kMaxPlayers + 1},
			{ "80 F9 ? 72 ? BA ? ? ? ? C7 44 24 ? ? ? ? ? 41 B9 ? ? ? ? 48 8D 0D ? ? ? ? 41 B8 ? ? ? ? E8 ? ? ? ? 84 C0 74 ? 0F B6 DB", 2, 0x20, kMaxPlayers + 1}, // removeCachedPlayerEntry
			{ "80 F9 ? 72 ? BA ? ? ? ? C7 44 24 ? ? ? ? ? 41 B9 ? ? ? ? 48 8D 0D ? ? ? ? 41 B8 ? ? ? ? E8 ? ? ? ? 84 C0 74 ? 0F B6 C3", 2, 0x20, kMaxPlayers + 1}, // _setPlayerCachedFastInstanceId
			{ "80 FB ? 72 ? BA ? ? ? ? C7 44 24 ? ? ? ? ? 41 B9 ? ? ? ? 48 8D 0D ? ? ? ? 41 B8 ? ? ? ? E8 ? ? ? ? 84 C0 0F 84 ? ? ? ? 8A CB", 2, 0x20, kMaxPlayers + 1},
			{ "48 85 C0 74 ? 83 61 ? ? B8 ? ? ? ? 66 83 61", -57, 0x20, kMaxPlayers + 1 }, // addCachedPlayerEntry
			//{ "83 F9 ? 7C ? BA ? ? ? ? C7 44 24 ? ? ? ? ? 41 B9 ? ? ? ? 48 8D 0D ? ? ? ? 41 B8 ? ? ? ? E8 ? ? ? ? 84 C0 74 ? 48 8D 0D ? ? ? ? 48 8B C3", 2, 0x20, kMaxPlayers + 1 }, // getPlayerCachedInTutorialState
			{ "83 F8 ? 72 ? C3 CC 0F 48 8B", 2, 0x20, kMaxPlayers + 1 },
			{ "80 FB ? 72 ? BA ? ? ? ? C7 44 24 ? ? ? ? ? 41 B9 ? ? ? ? 48 8D 0D ? ? ? ? 41 B8 ? ? ? ? E8 ? ? ? ? 84 C0 75 ? B0", 2, 0x20, kMaxPlayers + 1},
			{ "83 F9 ? 7C ? BA ? ? ? ? C7 44 24 ? ? ? ? ? 41 B9 ? ? ? ? 48 8D 0D ? ? ? ? 41 B8 ? ? ? ? E8 ? ? ? ? 84 C0 74 ? 48 8D 0D ? ? ? ? 48 8B C3", 2, 0x20, kMaxPlayers + 1 }
		});

		// Handle GetPlayerFastInstanceState getters
		// This function is axran
		{
			std::initializer_list<PatternPair> pairs = {
				{ "E8 ? ? ? ? 83 F8 ? 75 ? B8 ? ? ? ? EB ? 8A CB", 0 },
				{ "E8 ? ? ? ? 83 F8 ? 75 ? 48 85 DB 0F 84", 0 },
				{ "E8 ? ? ? ? 83 F8 ? 74 ? 32 C0 EB ? B0 ? 48 83 C4 ? 5B C3 CC 79", 0 },
				{ "E8 ? ? ? ? 0F B6 4F ? 3B C1", 0 },
				{ "E8 ? ? ? ? 83 F8 ? 74 ? 40 8A CE", 0 }
			};

			for (auto& entry : pairs)
			{
				hook::call(hook::get_pattern(entry.pattern, entry.offset), GetPlayerFastInstanceState);
			}
		}

		// Handle GetPlayerFastInstanceId getters
		// This function is also axran
		{
			std::initializer_list<PatternPair> pairs = {
				{ "E8 ? ? ? ? 98 48 83 C4 ? 5B", 0 },
				{ "E8 ? ? ? ? B9 ? ? ? ? 66 3B C1 0F 85", 0 },
				{ "E8 ? ? ? ? 0F B7 0D ? ? ? ? 66 3B C1", 0 },
				{ "E8 ? ? ? ? 66 41 3B C4 75 ? 83 BF", 0 },
				{ "E8 ? ? ? ? 0F BF C8 41 3B CC", 0 },
				{ "E8 ? ? ? ? 66 3B C3 74 ? 49 8B CE", 0 }, 
				{ "E8 ? ? ? ? 0F BF F8 41 BF", 0 }, 
				{ "E8 ? ? ? ? 40 84 ED 74 ? 80 BC 24", 0 }
			};

			for (auto& entry : pairs)
			{
				hook::call(hook::get_pattern(entry.pattern, entry.offset), GetPlayerFastInstanceId);
			}
		}
	}

	// Replace player bandwidth array related to resend timers.
	{
		constexpr size_t kBandwithArraySize = sizeof(uint32_t) * (static_cast<size_t>(kMaxPlayers) + 1);
		void** bandwidthRelatedArray = (void**)hook::AllocateStubMemory(kBandwithArraySize);
		memset(bandwidthRelatedArray, 0, kBandwithArraySize);

		RelocateRelative((void*)bandwidthRelatedArray, {
			{ "48 8D 3D ? ? ? ? B9 ? ? ? ? F3 AB 48 8D 8B", 3 },
			{ "48 8D 15 ? ? ? ? C7 04 82", 3 },
			{ "48 8D 0D ? ? ? ? 89 1C 81", 3 },
			{ "48 8D 05 ? ? ? ? 8B 14 B8 3B EA", 3 },
			{ "48 8D 0D ? ? ? ? 8B 04 81 C3 90 66 40 53", 3 }
		});

		PatchValue<uint32_t>({
			{ "B9 ? ? ? ? F3 AB 48 8D 8B ? ? ? ? 33 D2", 1, 0x20, kMaxPlayers + 1 },
		});
	}

	// Patch CNetworkDamageTracker
	{
		// 32/31 comparsions
		PatchValue<uint8_t>({
			// _addDamageDealtByPlayer
			{"80 7A ? ? 0F 28 F2 48 8B F2", 3, 0x20, kMaxPlayers + 1},
			// _getDamageDealtByPlayer
			{"80 7A ? ? 48 8B F9 72", 3, 0x20, kMaxPlayers + 1}
		});
	}

	// Patch netObject to account for >32 players
	{
		// 32/31 32bit comparsions
		PatchValue<uint32_t>({ 
			// rage::netObject::DependencyThreadUpdate
			{ "41 BF ? ? ? ? 8A 8C 10", 2, 0x20, kMaxPlayers + 1}
		});

		PatchValue<uint8_t>({
			// rage::netObject::CanCreateWithNoGameObject
			{ "80 79 ? ? 73 ? 32 C0", 3, 0x20, kMaxPlayers + 1 },
			// rage::netObject::CanPassControl
			{ "3C ? 73 ? 3A 46", 1, 0x20, kMaxPlayers + 1},
			// rage::netObject::SetOwner
			{ "80 F9 ? 73 ? E8 ? ? ? ? 48 8B D8 EB", 2, 0x20, kMaxPlayers + 1},
			// rage::netObject::IsPendingOwnerChange
			{ "80 79 ? ? 0F 92 C0 C3 48 8B 91", 3, 0x20,  kMaxPlayers + 1 },
		
			// NetObjVehicle scene/viewport related. Array access is patched elsewhere.
			{ "49 8B 7E ? 48 85 FF 0F 84 ? ? ? ? 48 8B 2D", 23, 0x20, kMaxPlayers + 1 }
		});
	}

	// rage::netPlayerMgrBase
	{
		 // Change count from 32 to 128
		PatchValue<uint32_t>({ 
			{ "C7 83 ? ? ? ? ? ? ? ? BA ? ? ? ? 48 89 AB", 6, 0x20, kMaxPlayers }
		});
	}

	// Replace 32/31 comparisions
	{
		std::initializer_list<PatternClampPair> list = {
			//CNetGamePlayer::IsPhysical
			{ "80 79 ? ? 0F 92 C0 C3 48 89 5C 24", 3, false },
			//rage::netPlayer::IsPhysical
			{ "80 7B ? ? 73 ? B2", 3, false },

			// unk local player related
			{ "80 7D ? ? 48 8B F8 72 ? 32 C0", 3, false },
			
			// CPhysical::_CorrectSyncedPosition
			// TODO: needs extra patching
			//{ "40 80 FE ? 72 ? BA ? ? ? ? C7 44 24 ? ? ? ? ? 41 B9 ? ? ? ? 48 8D 0D ? ? ? ? 41 B8 ? ? ? ? E8 ? ? ? ? 84 C0 0F 84", 3, false },

			// getNetPlayerFromGamerHandleIfInSession
			{ "48 8B C8 48 8B D6 E8 ? ? ? ? 84 C0 75 ? FE C3", 19, false },
			
			// Related to CNetworkPopulationResetMgr
			//{ "40 80 FF ? 73 ? 48 8B 4E", 3, false},
			//{ "80 FB ? 72 ? 48 8B 5C 24 ? 48 8B 6C 24 ? 48 8B 74 24 ? 48 8B 7C 24", 2, false},
			//{ "80 FB ? 72 ? 48 8B 5C 24 ? 48 8B 6C 24 ? 48 8B 74 24 ? 48 83 C4 ? 41 5F 41 5E 41 5D 41 5C 5F C3 83 FA", 2, false },

			// Ped Combat related
			
			// CNetGamePlayer related, Has a potentially unsafe bitset
			//{ "80 FA ? 72 ? BA ? ? ? ? C7 44 24 ? ? ? ? ? 41 B9 ? ? ? ? 48 8D 0D ? ? ? ? 41 B8 ? ? ? ? E8 ? ? ? ? 84 C0 74 ? 0F B6 C3 BA", 2, false },

			// CPedIntelligenceComponent::_unkTaskCombatRemoteShooting
			{ "80 FA ? 0F 83 ? ? ? ? 48 8B 05", 2, false },

			// CNetworkClearGangBountyEvent
			{ "80 3B ? 73 ? 48 8B CE", 2, false },

			// CNetObjProximityMigrateable::_getRelevancePlayers
			//{ "40 80 FF ? 0F 82 ? ? ? ? 0F 28 74 24 ? 4C 8D 5C 24 ? 49 8B 5B ? 48 8B C6", 3, false },

			//CNetObjGame::CanClone
			{ "80 7A ? ? 49 8B F8 48 8B DA 48 8B F1 72", 3, false},

			// getNetworkEntityOwner
			{ "80 F9 ? 72 ? 33 C0 C3 E9 ? ? ? ? 48 89 5C 24", 2, false },

			//FindNetworkPlayerPed
			{ "83 F9 ? 73 ? E8 ? ? ? ? 48 85 C0 74 ? 48 8B C8", 2, false },

			//rage::netObjectIDMgr::TryToAllocateInitialObjectIDs, removes need for ScMultiplayerImpl size patches
			//Also removes the need to patch session entering logic.
			{ "80 79 ? ? 0F 83 ? ? ? ? 44 38 7B", 3, false },
			{ "80 FB ? 72 ? BA ? ? ? ? C7 44 24 ? ? ? ? ? 41 B9 ? ? ? ? 48 8D 0D ? ? ? ? 41 B8 ? ? ? ? E8 ? ? ? ? 84 C0 74 ? 8A CB", 2, false },

			// rage::netObject::_doesPlayerHaveControlOverObject
			{ "80 79 ? ? 72 ? B0", 3, false },

			// Native Fixes
			{ "83 FB ? 73 ? 45 33 C0", 2, false }, // 0x862C5040F4888741
			{ "83 F9 ? 0F 83 ? ? ? ? B2", 2, false }, // 0x236321F1178A5446
			{ "83 F9 ? 73 ? 80 3D", 2, false }, // 0x93DC1BE4E1ABE9D1
			{ "48 85 C9 74 0F 83 FE 20", 7, false }, // 0x66B57B72E0836A76
			{ "83 F9 ? 73 ? B2", 2, false }, // 0x4CACA84440FA26F6 
			{ "83 38 ? 48 8B 01 0F 92 C2", 2, false }, // 0x255A5EF65EDA9167

			// netObject vtable functions
			// Some bitsets are accessed here.
			//{ "49 81 ? C0 7A 02 00 E8 F3 ? ? 00 40 8A F0 ? 20", 16, false },
			
			//TODO: Investigate further if these patches are needed
			//{ "E8 76 68 E6 FD 84 C0 0F 84 96 00 00 00 ? ? ? 20", 16, false },
			//{ "48 8B CB E8 77 66 05 00 84 C0 74 41 40 80 FF 20", 15, false }, 

			// player iteration
			// used for gang/bounty logic. Not worth patching for now.
			//{ "80 FB ? 72 ? B0 ? 48 8B 5C 24 ? 48 83 C4", 2, false },

			// getPlayer
			{ "83 F9 ? 73 ? E8 ? ? ? ? 48 83 C4 ? C3 90 23 E0", 2, false },
			{ "80 F9 ? 73 ? E8 ? ? ? ? 48 8B D8 48 85 C0", 2, false },

			// Ped Group player comparsions
			{ "80 79 ? ? 73 ? 0F B6 41", 3, false }, 
			{ "83 F8 ? 76 ? BA ? ? ? ? C7 44 24 ? ? ? ? ? 41 B8 ? ? ? ? 48 8D 0D ? ? ? ? 44 8D 4A ? E8 ? ? ? ? 84 C0 74 ? 48 69 C7", 2, true}
		};

		for (auto& entry : list)
		{
			auto location = hook::pattern(entry.pattern).count(1).get(0).get<uint8_t>(entry.offset);
			auto origVal= *location;
			assert(origVal == (entry.clamp ? 31 : 32));
			hook::put<uint8_t>(location, (entry.clamp ? kMaxPlayers : kMaxPlayers + 1));
		}
	}

	// Replace 32 array iterations
	{
		std::initializer_list<PatternClampPair> list = {
			// Player Cache Data Initalization
			{ "44 8D 41 ? 33 D2 4C 8D 0D", 3, true },
		};

		for (auto& entry : list)
		{
			auto location = hook::pattern(entry.pattern).count(1).get(0).get<uint8_t>(entry.offset);
			auto origVal = *location;
			assert(origVal == 32 || origVal == 31);
			hook::put<uint8_t>(location, origVal == 31 ? kMaxPlayers - 1 : kMaxPlayers);
		}
	}

	// CPedIntelligenceComponent, this has several atArrays that are sized for 32 players (or 1 if not-networked)
	{
		// Set maxPlayers networked to 127, as it increments the value by one later on
		hook::put<uint8_t>(hook::get_pattern("8D 43 ? 0F 45 D8 0F B7 87", 2), 0x7F);
		// Another atArray, set elsewhere inside of the constructor, Same behaviour as above.
		hook::put<uint8_t>(hook::get_pattern("83 E2 ? FF C2 E8 ? ? ? ? 66 3B 7B", 2), 0x7F);
	}

	// Support entity migration for >32 in CNetObjProximityMigrateable::_passOutOfScope & CNetObjPedBase::_passOutOfScope
	{
#ifdef _DEBUG
		RunIncreaseFunctionStackNegativePreflightTest();
#endif

		// 256 * 8: 256 players, ptr size
		// 256 * 4: 256 players, int size
		constexpr int ptrsBase = 0x20;
		constexpr int stackSize = (ptrsBase + (256 * 8) + (256 * 4));
		constexpr int intsBase = ptrsBase + (256 * 8);

		// CNetObjProximityMigrateable::_passOutOfScope
		IncreaseFunctionStack<stackSize>("CNetObjProximityMigrateable::_passOutOfScope", hook::get_pattern<char>("48 81 EC ? ? ? ? 80 3D ? ? ? ? ? 48 8B D9 0F 84", -0x15), { { 0x120, intsBase } });
		// CNetObjPedBase::_passOutOfScope
		IncreaseFunctionStack<stackSize>("CNetObjPedBase::_passOutOfScope", hook::get_pattern<char>("48 81 EC ? ? ? ? 48 8B 71 ? 48 8B D9 48 85 F6", -0x15), { { 0x120, intsBase } });
	}

	// Resize stack to support >32 players for boat population turn taking
	{
		constexpr int ptrsBase = 0x30;
		constexpr int stackSize = ptrsBase + (kMaxPlayers * 8) + 0x10;
		constexpr int intBase = ptrsBase + (kMaxPlayers * 8);

		IncreaseFunctionStack<stackSize>("boat population turn taking", hook::get_pattern<char>("48 81 EC ? ? ? ? 8B E9 E8", -0x10), { { 0x120, intBase } });
	}

	// Resize stack to support >32 players when updating task sequences
	{
		constexpr int ptrsBase = 0x40;
		constexpr int stackSize = ptrsBase + (kMaxPlayers * 8) + 0x10;
		constexpr int intBase = ptrsBase + (kMaxPlayers * 8);
 
		IncreaseFunctionStack<stackSize>("task-sequence update", hook::get_pattern<char>("48 81 EC ? ? ? ? 41 8A D9 45 8B F8", -24), { { 0x188, intBase } });
	}

	// Resize stack to support >32 players with REQUEST_IS_VOLUME_EMPTY netEvent
	{
		constexpr int ptrsBase = 0x20;
		constexpr int arraySize = (kMaxPlayers * 8);
		constexpr int stackSize = ptrsBase + arraySize;

		IncreaseFunctionStack<stackSize, 2048, 8>("REQUEST_IS_VOLUME_EMPTY", hook::get_pattern<char>("48 81 EC ? ? ? ? 41 8A D8 4C 8B F2 4C 8B F9", -0x14), { });
		// memset 0x100 -> arraySize
		hook::put<uint32_t>(hook::get_pattern<uint32_t>("41 B8 ? ? ? ? 48 8D 4C 24 ? E8 ? ? ? ? 84 DB", 2), arraySize);
	}

	// Resize stack to support extra bitsets related to NETWORK_BOUNTY_HUNT_EVENT netEvent
	{
		constexpr int ptrsBase = 0x30;
		// 0x30: previous stack size (also containing an int[1])
		// 16: extra int[4] ontop of present int[1] allocation.
		constexpr int stackSize = ptrsBase + 16;
		IncreaseFunctionStack<stackSize>("NETWORK_BOUNTY_HUNT_EVENT", hook::get_pattern<char>("48 83 EC ? 83 B9 ? ? ? ? ? 4C 8B FA 48 8B F9", -0x14), {});
	}

	// Resize stack to support new bitset size for CGivePickupRewardsEvent
	{
		const int ptrsBase = 0x20;
		// 0x20: previous stack size, containing an int[1] bitset.
		// +16 for an extra int[4] to go ontop of the int[1] allocation at the end of the old stack.
		constexpr int stackSize = ptrsBase + 16;
		IncreaseFunctionStack<stackSize>("CGivePickupRewardsEvent", hook::get_pattern("48 83 EC ? 8B 1D ? ? ? ? 4C 8B F1", -0x14), {});
	}

	// Resize stack for pending players
	{
		constexpr int ptrsBase = 0x130;
		constexpr int intSize = 0x20 + (sizeof(void*) * kMaxPlayers + 1);
		constexpr int stackSize = ptrsBase + (sizeof(void*) * kMaxPlayers);

		IncreaseFunctionStack<stackSize>("pending players", hook::get_pattern<char>("48 8B C4 48 89 58 ? 48 89 68 ? 48 89 70 ? 57 41 54 41 55 41 56 41 57 48 81 EC ? ? ? ? 4C 8D B1"), { { 0x120, intSize } });
	}

#if 0
	// Resize stack for CTheScripts::_getClosestPlayer
	{
		// 0x50: previous stack size
		// 16: extra int[3] ontop of present int[2] allocation and stack alignment 
		constexpr int stackSize = 0x50 + 16;
		IncreaseFunctionStack<stackSize>("CTheScripts::_getClosestPlayer", hook::get_pattern<char>("48 83 EC ? 0F 29 70 ? 33 ED 0F 29 78 ? 0F 57 FF", -0x10), {});
	}
#endif

	// Patch bubble join to prevent writing out of bounds for player objects
	{
		auto location = hook::get_pattern("44 0F B6 4E ? 0F B6 40");

		static struct : jitasm::Frontend
		{
			uintptr_t retnSuccess;
			uintptr_t retnFail;

			void Init(uintptr_t success, uintptr_t failure)
			{
				retnSuccess = success;
				retnFail = failure;
			}

			virtual void InternalMain() override
			{
				// Original code
				movzx(r9d, byte_ptr[rsi + 0x10]);
				movzx(eax, byte_ptr[rax + 0x20]);

				cmp(eax, 0x20);
				jge("Fail");

				mov(r11, retnSuccess);
				jmp(r11);

				L("Fail");
				mov(r11, retnFail);
				jmp(r11);
			}
		} patchStub;

		const uintptr_t retnSuccess = (uintptr_t)location + 9;
		const uintptr_t retnFail = retnSuccess + 0x19;

		hook::nop(location, 9);
		patchStub.Init(retnSuccess, retnFail);
		hook::jump_reg<5>(location, patchStub.GetCode());
	}

	// Extend bitshift in order to not lead to crashes 
	//TODO: Resize struct, stack and rewrite logic to handle the new bitset size. But for now this is a good enough temporary solution.
	hook::put<uint8_t>(hook::get_pattern("48 C1 EA ? 8B 44 94 ? 0F AB C8 48 8B CE", 3), 8);

	// Jump over a 32 sized bitset tied to CNetObjPedBase ownership migration until we can resize it, corrupts a task related pointer which is not great.
	hook::put<uint8_t>(hook::get_pattern("74 ? 45 33 C0 48 8D 4C 24 ? 48 8B D3 E8 ? ? ? ? 0F 28 44 24"), 0xEB);

	// Skip unused host kick related >32-unsafe arrays in onesync
	hook::call(hook::get_pattern("E8 ? ? ? ? 84 C0 75 ? 8B 05 ? ? ? ? 33 C9 89 44 24"), Return<true, false>);
	hook::call(hook::get_pattern("E8 ? ? ? ? 84 C0 75 ? 80 7B ? ? 73 ? 48 8B CB"), Return<true, false>);

	// nop "Last Too Many Objects ACK" network log, indexes an 32 sized array without a < 32 check
	{
		auto location = hook::get_pattern("4C 8D 05 ? ? ? ? 48 8D 15 ? ? ? ? 4C 8B 10 45 8B 8C 8E");
		hook::nop(location, 32);
	}

	// Remove network text chat. Unused in RedM/RDR but uses 32 sized arrays with minimal checks
	{
		// Update
		hook::nop(hook::get_pattern("E8 ? ? ? ? E8 ? ? ? ? 45 84 F6 74", -23), 28);

		// AddPlayer
		hook::nop(hook::get_pattern("48 8B 0D ? ? ? ? E8 ? ? ? ? 84 C0 74 ? 48 8B 0D ? ? ? ? 44 8B C7"), 34);
	}

	// Temporarily disable network voice chat. RDR3's implementation slightly differs from GTA V's and requires further investigation as it has several 32-sized arrays 
	{
		hook::return_function(hook::get_call(hook::get_pattern("E8 ? ? ? ? 48 8D 7B ? 48 8B CF E8 ? ? ? ? 84 C0")));

		hook::return_function(hook::get_pattern("48 8B C4 48 89 58 ? 48 89 68 ? 48 89 70 ? 48 89 78 ? 41 54 41 56 41 57 48 83 EC ? 48 8B D9 E8 ? ? ? ? 8B F0"));
	}

	// Temporary, CRespawnPlayerPedEvent has a int32 bitset with no >32 check, the event will need to be reworked in the future as it depends on this bitset
	// otherwise some unexpected behaviour with leftover ped can occur. But good enough for testing.
	hook::nop(hook::get_pattern("8B 44 86 ? 0F A3 C8 73 ? 0F B7 56"), 7); 

	//TEMPORARY: this has no >32 checks and writes into two bitsets located in CNetObjPlayer with critical data next to it. you can probably imagine what happens...
	//In onesync this logic is redundant. But still gets called in player respawn events replies.
	hook::return_function(hook::get_pattern("48 89 5C 24 ? 48 89 6C 24 ? 48 89 74 24 ? 57 48 83 EC ? 48 8B 01 49 8B D8 40 8A EA 48 8B F1"));

	// Unsafe >32 out of bound reads to player objects data, which isn't used (or populated) in onesync.
	{
		auto location = hook::get_pattern("E8 ? ? ? ? E8 ? ? ? ? 80 A7 ? ? ? ? ? C0 E0");
		hook::set_call(&g_origunkNetworkObjectMgr__AccessObjects, location);
		hook::call(location, unkNetworkObjectMgr__AccessObjects);
	}

	// NetworkObjectMgr bitset update. Manages several int32 bitsets.
	// Only some of these bitsets are relevant for OneSync along with the focus position call.
	{
		auto location = hook::get_pattern("E8 ? ? ? ? 40 84 F6 74 ? 48 8B CF E8 ? ? ? ? 48 8B CF");
		hook::set_call(&g_origNetworkObjectMgr__UpdateBitsets, location);
		hook::call(location, CNetworkObjectMgr__UpdateBitsets);
	}

	// Rewrite functions to account for extended players
	MH_Initialize();
	// Don't broadcast script info for script created vehicles in OneSync.
	MH_CreateHook(hook::get_pattern("48 89 5C 24 ? 48 89 74 24 ? 48 89 7C 24 ? 55 48 8B EC 48 81 EC ? ? ? ? 48 83 79"), unkRemoteBroadcast, (void**)&g_unkRemoteBroadcast);
	// Don't call init related object iteration (32-sized player object array with no >32 check)
	MH_CreateHook(hook::get_call(hook::get_pattern("E8 ? ? ? ? 48 8B 0D ? ? ? ? BA ? ? ? ? E8 ? ? ? ? 48 8B 0D ? ? ? ? E8 ? ? ? ? 48 8D 0D")), unkP2PObjectInit, (void**)&g_unkP2PObjectInit);
	MH_CreateHook(hook::get_pattern("48 8B 0F 0F B6 51 19 48 03 D2 49 8B 5C D6 08", -49), unkP2PObjectInit, NULL);

	// Update Player Focus Positions to support 128 players.
	MH_CreateHook(hook::get_pattern("0F A3 D0 0F 92 C0 88 06", -0x76), rage::GetPlayerFocusPosition, (void**)&g_origGetNetPlayerRelevancePosition);
	MH_CreateHook(hook::get_pattern("74 ? 4C 8D 44 24 ? C6 44 24 ? ? 48 8B D6", -68), rage::UpdatePlayerFocusPosition, (void**)&g_origUpdatePlayerFocusPosition);

	// Allocate greater sized bitsets to avoid stack corruption
	MH_CreateHook(hook::get_pattern("48 89 5C 24 ? 4C 89 44 24 ? 55 56 57 41 54 41 55 41 56 41 57 48 83 EC ? 65 4C 8B 14 25"), sub_1422B40D4, (void**)&g_sub_1422B40D4);
	MH_CreateHook(hook::get_pattern("4D 8B 04 C0 4E 39 3C 01 75 ? 33 C0 89 02", -0x39), _unkPlayerFootstepBitset, (void**)&g_unkPlayerFootstepBitset);

	MH_CreateHook(hook::get_pattern("33 DB 0F 29 70 D8 49 8B F9 4D 8B F0", -0x1B), GetPlayersNearPoint, (void**)&g_origGetPlayersNearPoint);

	//TEMP: Potentially can overflow and lead to issues, and this logic isn't important in onesync at the moment.
	MH_CreateHook(hook::get_pattern("48 89 5C 24 ? 55 56 57 41 54 41 55 41 56 41 57 48 83 EC ? 65 48 8B 0C 25 ? ? ? ? 4C 8B F2"), sub_1424, NULL);
	MH_CreateHook(hook::get_pattern("48 89 4C 24 ? 53 55 56 57 41 54 41 55 41 56 41 57 B8 ? ? ? ? E8 ? ? ? ? 48 2B E0 48 8B F9"), netArrayManager__Update, (void**)&g_netArrayManager__Update);
	MH_CreateHook(hook::get_pattern("40 55 53 56 57 41 54 41 55 41 56 41 57 48 8D 6C 24 ? 48 81 EC ? ? ? ? 33 F6"), unkBandwidthTelemetry, (void**)&g_unkBandwidthTelemetry);

	MH_EnableHook(MH_ALL_HOOKS);
});
