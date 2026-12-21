import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs

/-!
# R136_j0.1: GLV 2D Scalar Multiplication Recombination
Over any `AddCommGroup G`, if `phiP = lam • P` and `k = k1 + k2 * lam`, then
`k • P = k1 • P + k2 • phiP`.
-/

theorem glv_scalar_recombine {G : Type*} [AddCommGroup G]
    (P phiP : G) (k k1 k2 lam : ℤ)
    (hphi : phiP = lam • P) (hk : k = k1 + k2 * lam) :
    k • P = k1 • P + k2 • phiP := by
  rw [hk, hphi, add_zsmul, mul_zsmul]
