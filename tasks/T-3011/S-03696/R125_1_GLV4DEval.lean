import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R125.1: 4D GLV / GLS Endomorphism Multi-Scalar Evaluation
In any AddCommGroup, if `P1 = lam1 • P`, `P2 = lam2 • P`, `P3 = lam3 • P`, and
`k = k0 + k1 * lam1 + k2 * lam2 + k3 * lam3`, then
`k0 • P + k1 • P1 + k2 • P2 + k3 • P3 = k • P`.
-/

theorem glv_4d_endomorphism_eval
    {G : Type*} [AddCommGroup G]
    (P P1 P2 P3 : G) (k k0 k1 k2 k3 lam1 lam2 lam3 : ℤ)
    (h1 : P1 = lam1 • P) (h2 : P2 = lam2 • P) (h3 : P3 = lam3 • P)
    (hk : k = k0 + k1 * lam1 + k2 * lam2 + k3 * lam3) :
    k0 • P + k1 • P1 + k2 • P2 + k3 • P3 = k • P := by
  rw [h1, h2, h3, hk, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← add_zsmul, ← add_zsmul, ← add_zsmul]
