import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R116.1: KZG Quadratic Polynomial Commitment Evaluation
In any AddCommGroup with SRS `S0 = gen`, `S1 = tau • gen`, `S2 = (tau * tau) • gen`,
the commitment `c0 • S0 + c1 • S1 + c2 • S2` equals `(c0 + c1 * tau + c2 * (tau * tau)) • gen`.
-/

theorem kzg_poly_commit_eval
    {G : Type*} [AddCommGroup G]
    (gen S0 S1 S2 : G) (c0 c1 c2 tau : ℤ)
    (h0 : S0 = gen) (h1 : S1 = tau • gen) (h2 : S2 = (tau * tau) • gen) :
    c0 • S0 + c1 • S1 + c2 • S2 = (c0 + c1 * tau + c2 * (tau * tau)) • gen := by
  rw [h0, h1, h2, ← mul_zsmul, ← mul_zsmul, ← add_zsmul, ← add_zsmul]
