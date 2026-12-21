import Mathlib

namespace R90_1_PseudoMersenneFold

/-- Exact pseudo-Mersenne folding congruence for `p = 2^k - c`:
replacing the upper limb `2^k * a_hi` by `c * a_hi` preserves the residue modulo `2^k - c`. -/
theorem pseudo_mersenne_fold_modEq (k : ℕ) (c a_lo a_hi : ℤ) :
    a_lo + c * a_hi ≡ a_lo + (2 : ℤ) ^ k * a_hi [ZMOD ((2 : ℤ) ^ k - c)] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨a_hi, ?_⟩
  ring

/-- Two-step Solinas/pseudo-Mersenne limb-reduction bound: if `0 ≤ a_lo < 2^k` and
`0 ≤ a_hi < 2^k` with `0 ≤ c`, then `a_lo + c * a_hi < (c + 1) * 2^k`. -/
theorem pseudo_mersenne_fold_bound (k : ℕ) (c a_lo a_hi : ℤ)
    (hc : 0 ≤ c) (hlo : a_lo < (2 : ℤ) ^ k) (hhi : a_hi < (2 : ℤ) ^ k) :
    a_lo + c * a_hi < (c + 1) * (2 : ℤ) ^ k := by
  nlinarith

end R90_1_PseudoMersenneFold
