import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R131.1: RFC 9497 OPRF Blinding / Unblinding Exactness
In any AddCommGroup with `r_inv * r = 1`, `r_inv • (k • (r • M)) = k • M`.
-/

theorem oprf_blind_unblind_exact
    {G : Type*} [AddCommGroup G]
    (M : G) (k r r_inv : ℤ)
    (hinv : r_inv * r = 1) :
    r_inv • (k • (r • M)) = k • M := by
  rw [← mul_zsmul, ← mul_zsmul]
  have hk : (r_inv * k) * r = k := by
    calc (r_inv * k) * r = k * (r_inv * r) := by ring
      _ = k * 1 := by rw [hinv]
      _ = k := by ring
  rw [hk]
