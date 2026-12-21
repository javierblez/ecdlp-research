import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R115.1: Bulletproofs IPA Generator-Commitment Folding
In any AddCommGroup with `u * v = 1`, the folded generator commitment satisfies
`(u * a1 + v * a2) • (v • G1 + u • G2) = (u * u) • (a1 • G2) + (a1 • G1 + a2 • G2) + (v * v) • (a2 • G1)`.
-/

theorem ipa_generator_folding
    {G : Type*} [AddCommGroup G]
    (G1 G2 : G) (a1 a2 u v : ℤ)
    (huv : u * v = 1) :
    (u * a1 + v * a2) • (v • G1 + u • G2) =
      (u * u) • (a1 • G2) + (a1 • G1 + a2 • G2) + (v * v) • (a2 • G1) := by
  rw [smul_add, add_zsmul, add_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
  rw [← mul_zsmul, ← mul_zsmul]
  have h1 : (u * a1) * v = a1 := by
    calc (u * a1) * v = a1 * (u * v) := by ring
      _ = a1 * 1 := by rw [huv]
      _ = a1 := by ring
  have h2 : (v * a2) * u = a2 := by
    calc (v * a2) * u = a2 * (u * v) := by ring
      _ = a2 * 1 := by rw [huv]
      _ = a2 := by ring
  have h3 : (u * a1) * u = (u * u) * a1 := by ring
  have h4 : (v * a2) * v = (v * v) * a2 := by ring
  rw [h1, h2, h3, h4]
  abel
