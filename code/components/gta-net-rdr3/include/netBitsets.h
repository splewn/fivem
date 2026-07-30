#pragma once

#include <StdInc.h>

namespace rage
{
class atPlayerBitsets
{
public:
	/// <summary>
	/// Tests whether a physical player index is set in the bitset.
	/// </summary>
	/// <param name="physicalIndex">netPlayer's physical index</param>
	/// <returns>True if the physicalIndex bit is set and within valid bounds [0..127]</returns>
	bool IsSet(uint8_t physicalIndex) const
	{
		if (physicalIndex >= kMaxPlayers)
		{
			return false;
		}
		const uint32_t wordIndex = physicalIndex / 32;
		const uint32_t bit = physicalIndex & 0x1F;
		const uint32_t mask = uint32_t(1) << bit;
		return (m_bits[wordIndex] & mask) != 0;
	}

	/// <summary>
	/// Sets a bitset value for the player's physical index.
	/// </summary>
	/// <param name="physicalIndex">netPlayer's physical index</param>
	void SetValue(uint8_t physicalIndex)
	{
		if (physicalIndex >= kMaxPlayers)
		{
			return;
		}
		const uint32_t wordIndex = physicalIndex / 32;
		const uint32_t bit = physicalIndex & 0x1F;
		const uint32_t mask = uint32_t(1) << bit;
		m_bits[wordIndex] |= mask;
	}

	/// <summary>
	/// Clears all values stored within the bitset.
	/// </summary>
	void Clear()
	{
		memset(&m_bits, 0, sizeof(m_bits));
	}

	/// <summary>
	/// Clears the value stored for that player's physical index.
	/// </summary>
	/// <param name="physicalIndex">netPlayer's physical index</param>
	void ClearValue(uint8_t physicalIndex)
	{
		if (physicalIndex >= kMaxPlayers)
		{
			return;
		}
		const uint32_t wordIndex = physicalIndex / 32;
		const uint32_t bit = physicalIndex & 0x1F;
		const uint32_t mask = uint32_t(1) << bit;
		m_bits[wordIndex] &= ~mask;
	}

private:
	static constexpr int kMaxPlayers = 128;
	uint32_t m_bits[kMaxPlayers / 32];
};

static_assert(sizeof(atPlayerBitsets) == 16, "atPlayerBitsets size must be exactly 16 bytes for 128 players");
}
