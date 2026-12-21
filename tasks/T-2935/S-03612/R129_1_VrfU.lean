import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R129.1: RFC 9381 ECVRF Generator-Base Check (U)
In any AddCommGroup, if `Y = x • G` and `s = k + c * x`, then `s • G - c • Y = k • G`.
-/

theorem ecvrf_u_verify
    {G : Type*} [AddCommGroup G]
    (gen Y : G) (x k c s : ℤ)
    (hY : Y = x • gen) (hs : s = k + c * x) :
    s • gen - c • Y = k • gen := by
  rw [hs, hY, add_zsmul, ← mul_zsmul]
  abel
