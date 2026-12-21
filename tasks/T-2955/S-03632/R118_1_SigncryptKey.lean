import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R118.1: Zheng EC Signcryption Shared-Key Recovery
In any AddCommGroup, if `Y_a = x_a • G`, `Y_b = x_b • G`, and `s * (r + x_a) = k`,
then `(s * x_b) • (Y_a + r • G) = k • Y_b`.
-/

theorem signcrypt_key_recovery
    {G : Type*} [AddCommGroup G]
    (gen Y_a Y_b : G) (x_a x_b k r s : ℤ)
    (hYa : Y_a = x_a • gen) (hYb : Y_b = x_b • gen)
    (hs : s * (r + x_a) = k) :
    (s * x_b) • (Y_a + r • gen) = k • Y_b := by
  rw [hYa, hYb, ← add_zsmul, ← mul_zsmul, ← mul_zsmul]
  congr 1
  calc (s * x_b) * (x_a + r) = (s * (r + x_a)) * x_b := by ring
    _ = k * x_b := by rw [hs]
