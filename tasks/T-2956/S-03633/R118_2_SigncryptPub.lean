import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R118.2: Zheng EC Signcryption Public Ephemeral Recovery
In any AddCommGroup, if `Y_a = x_a • G` and `s * (r + x_a) = k`, then `s • (Y_a + r • G) = k • G`.
-/

theorem signcrypt_public_ephemeral
    {G : Type*} [AddCommGroup G]
    (gen Y_a : G) (x_a k r s : ℤ)
    (hYa : Y_a = x_a • gen) (hs : s * (r + x_a) = k) :
    s • (Y_a + r • gen) = k • gen := by
  rw [hYa, ← add_zsmul, ← mul_zsmul]
  congr 1
  calc s * (x_a + r) = s * (r + x_a) := by ring
    _ = k := hs
