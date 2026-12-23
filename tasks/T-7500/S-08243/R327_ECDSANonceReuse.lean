import Mathlib.Tactic

namespace ECDLP.R327

/-- `ECDLP.R327.H2`: ECDSA nonce-reuse elimination.
For two ECDSA signatures sharing nonce point x-coordinate `x` and nonce `k`,
with `s₁ k = z₁ + x d` and `s₂ k = z₂ + x d` in `ZMod r`, if
`s₁ ≠ s₂` and `x ≠ 0`, then both `k` and `d` are exposed:
`(s₁-s₂)k = z₁-z₂`,
`(s₁ z₂ - s₂ z₁) + (s₁-s₂) x d = 0`,
`k = (z₁-z₂)/(s₁-s₂)`, and
`d = -(s₁ z₂ - s₂ z₁)/((s₁-s₂)x)`. -/
theorem H2 (r : ℕ) [Fact (Nat.Prime r)]
    (k d x z1 z2 s1 s2 : ZMod r)
    (hs1 : s1 * k = z1 + x * d) (hs2 : s2 * k = z2 + x * d)
    (hden : s1 - s2 ≠ 0) (hx : x ≠ 0) :
    (s1 - s2) * k = z1 - z2 ∧
    (s1 * z2 - s2 * z1) + (s1 - s2) * x * d = 0 ∧
    k = (z1 - z2) / (s1 - s2) ∧
    d = -(s1 * z2 - s2 * z1) / ((s1 - s2) * x) := by
  have hk : (s1 - s2) * k = z1 - z2 := by
    linear_combination hs1 - hs2
  have hd : (s1 * z2 - s2 * z1) + (s1 - s2) * x * d = 0 := by
    linear_combination s2 * hs1 - s1 * hs2
  have hkdiv : k = (z1 - z2) / (s1 - s2) := by
    rw [eq_div_iff hden]
    rw [mul_comm]
    exact hk
  have hxden : (s1 - s2) * x ≠ 0 := mul_ne_zero hden hx
  have hddiv : d = -(s1 * z2 - s2 * z1) / ((s1 - s2) * x) := by
    rw [eq_div_iff hxden]
    linear_combination hd
  exact ⟨hk, hd, hkdiv, hddiv⟩

end ECDLP.R327
