import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B14G_1

/-- Schnorr nonce-reuse and affine-correlated nonce (`k2 = α*k1 + β`) closed-form secret-key
    recovery over `ℤ`. -/
theorem schnorr_affine_nonce_key_recovery (x k1 k2 alpha beta c1 c2 s1 s2 : ℤ)
    (hs1 : s1 = k1 + c1 * x) (hs2 : s2 = k2 + c2 * x)
    (haff : k2 = alpha * k1 + beta) :
    s2 - alpha * s1 - beta = (c2 - alpha * c1) * x ∧
    (k1 = k2 → s1 - s2 = (c1 - c2) * x) := by
  constructor
  · rw [hs1, hs2, haff]; ring
  · intro heq; rw [hs1, hs2, heq]; ring

/-- Group-level Schnorr affine-nonce extraction directly from public verification equations
    `s1•P = R1 + c1•Y`, `s2•P = R2 + c2•Y`, and known affine nonce relation `R2 = α•R1 + β•P`. -/
theorem schnorr_group_affine_extraction {G : Type*} [AddCommGroup G]
    (P Y R1 R2 : G) (alpha beta c1 c2 s1 s2 : ℤ)
    (hv1 : s1 • P = R1 + c1 • Y) (hv2 : s2 • P = R2 + c2 • Y)
    (hR : R2 = alpha • R1 + beta • P) :
    (s2 - alpha * s1 - beta) • P = (c2 - alpha * c1) • Y := by
  have h1 : (alpha * s1) • P = alpha • R1 + (alpha * c1) • Y := by
    rw [mul_zsmul, hv1, zsmul_add, mul_zsmul]
  calc (s2 - alpha * s1 - beta) • P
      = s2 • P - (alpha * s1) • P - beta • P := by rw [sub_zsmul, sub_zsmul]; abel
    _ = (alpha • R1 + beta • P + c2 • Y) - (alpha • R1 + (alpha * c1) • Y) - beta • P := by
        rw [hv2, hR, h1]
    _ = c2 • Y - (alpha * c1) • Y := by abel
    _ = (c2 - alpha * c1) • Y := by rw [sub_zsmul]; abel

end B14G_1
