import Mathlib.Tactic.NormNum

namespace B20A_1

def pStark : ℤ := 2 ^ 251 + 17 * 2 ^ 192 + 1
def bStark : ℤ := 0x6f21413efbe40de150e596d72f7a8c5609ad26c15c915c1f4cdfcb99cee9e89
def nStark : ℤ := 0x800000000000010ffffffffffffffffb781126dcae7b2321e66a241adc64d2f
def GxStark : ℤ := 0x1ef15c18599971b7beced415a40f0c7deacfd9b0d1819e03d723d8bc943cfca
def GyStark : ℤ := 0x5668060aa49730b7be4801df46ec62de53ecd11abe43a32873000c36e8dc1f

/-- Machine-checked StarkNet `StarkCurve` (`y^2 = x^3 + x + b` over `p = 2^251 + 17*2^192 + 1`):
    high 2-adicity `(p - 1) % 2^192 = 0`, `p % 12 = 5`, official base point `G` on curve,
    non-singular discriminant, and strict Hasse bound. -/
theorem starknet_starkcurve_cert :
    pStark % 12 = 5 ∧
    (pStark - 1) % (2 ^ 192) = 0 ∧
    (GyStark ^ 2 - (GxStark ^ 3 + GxStark + bStark)) % pStark = 0 ∧
    (4 + 27 * bStark ^ 2) % pStark ≠ 0 ∧
    (pStark + 1 - nStark) ^ 2 < 4 * pStark := by
  unfold pStark bStark nStark GxStark GyStark
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end B20A_1
