import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R115.2: Bulletproofs IPA Inner-Product Scalar Folding
In any AddCommGroup with `u * v = 1`, the folded inner-product scalar satisfies
`((u * a1 + v * a2) * (v * b1 + u * b2)) • H = (u * u) • ((a1 * b2) • H) + ((a1 * b1 + a2 * b2) • H) + (v * v) • ((a2 * b1) • H)`.
-/

theorem ipa_scalar_folding
    {G : Type*} [AddCommGroup G]
    (H : G) (a1 a2 b1 b2 u v : ℤ)
    (huv : u * v = 1) :
    ((u * a1 + v * a2) * (v * b1 + u * b2)) • H =
      (u * u) • ((a1 * b2) • H) + ((a1 * b1 + a2 * b2) • H) + (v * v) • ((a2 * b1) • H) := by
  rw [← mul_zsmul, ← mul_zsmul, ← add_zsmul, ← add_zsmul]
  congr 1
  calc (u * a1 + v * a2) * (v * b1 + u * b2)
      = (u * u) * (a1 * b2) + (a1 * b1 + a2 * b2) * (u * v) + (v * v) * (a2 * b1) := by ring
    _ = (u * u) * (a1 * b2) + (a1 * b1 + a2 * b2) * 1 + (v * v) * (a2 * b1) := by rw [huv]
    _ = (u * u) * (a1 * b2) + (a1 * b1 + a2 * b2) + (v * v) * (a2 * b1) := by ring
