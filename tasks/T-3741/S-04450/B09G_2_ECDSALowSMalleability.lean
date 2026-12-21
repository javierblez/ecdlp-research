import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Linarith

namespace B09G_2

/-- ECDSA signature malleability theorem over any `AddCommGroup G`: since `-R` has the same
    `x`-coordinate `r` as `R`, whenever `n • R = 0` and `(r, s)` satisfies `s • R = z • P + r • Q`,
    the malleable twin `(r, n - s)` satisfies `(n - s) • (-R) = z • P + r • Q`. -/
theorem ecdsa_malleable_twin {G : Type*} [AddCommGroup G]
    (P Q R : G) (n r s z : ℤ)
    (hord : n • R = 0) (hver : s • R = z • P + r • Q) :
    (n - s) • (-R) = z • P + r • Q := by
  rw [zsmul_neg, sub_zsmul, hord, zero_add, neg_neg, hver]

/-- Unique BIP-62 / BIP-146 low-`S` canonicalization for any odd prime group order `n = 2*m + 1`:
    for every `0 < s < n`, strictly one of `s` or `n - s` lies in `(0, m]`. -/
theorem ecdsa_low_s_unique (m s : ℤ) (hs0 : 0 < s) (hsn : s < 2 * m + 1) :
    ((0 < s ∧ s ≤ m) ∧ ¬ (2 * m + 1 - s ≤ m)) ∨
    (¬ (s ≤ m) ∧ (0 < 2 * m + 1 - s ∧ 2 * m + 1 - s ≤ m)) := by
  by_cases h : s ≤ m
  · left; exact ⟨⟨hs0, h⟩, by omega⟩
  · right; exact ⟨h, ⟨by omega, by omega⟩⟩

end B09G_2
