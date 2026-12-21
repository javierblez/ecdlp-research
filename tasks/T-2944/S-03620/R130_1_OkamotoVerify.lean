import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R130.1: Okamoto Two-Generator Sigma Protocol Completeness
In any AddCommGroup, if `Y = x1 • G + x2 • H`, `R = k1 • G + k2 • H`,
`s1 = k1 + c * x1`, and `s2 = k2 + c * x2`, then `s1 • G + s2 • H = R + c • Y`.
-/

theorem okamoto_verify_complete
    {G : Type*} [AddCommGroup G]
    (gen H Y R : G) (x1 x2 k1 k2 c s1 s2 : ℤ)
    (hY : Y = x1 • gen + x2 • H) (hR : R = k1 • gen + k2 • H)
    (hs1 : s1 = k1 + c * x1) (hs2 : s2 = k2 + c * x2) :
    s1 • gen + s2 • H = R + c • Y := by
  rw [hs1, hs2, hY, hR, add_zsmul, add_zsmul, smul_add, ← mul_zsmul, ← mul_zsmul]
  abel
