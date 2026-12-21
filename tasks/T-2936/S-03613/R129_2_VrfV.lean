import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R129.2: RFC 9381 ECVRF Hash-Base Check (V)
In any AddCommGroup, if `Gamma = x • H` and `s = k + c * x`, then `s • H - c • Gamma = k • H`.
-/

theorem ecvrf_v_verify
    {G : Type*} [AddCommGroup G]
    (H Gamma : G) (x k c s : ℤ)
    (hG : Gamma = x • H) (hs : s = k + c * x) :
    s • H - c • Gamma = k • H := by
  rw [hs, hG, add_zsmul, ← mul_zsmul]
  abel
