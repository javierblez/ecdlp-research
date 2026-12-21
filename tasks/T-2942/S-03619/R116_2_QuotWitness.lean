import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R116.2: KZG Quotient Witness Commitment
In any AddCommGroup with SRS `S0 = gen`, `S1 = tau • gen`, the quotient witness
`W = (c1 + c2 * z) • S0 + c2 • S1` equals `((c1 + c2 * z) + c2 * tau) • gen`.
-/

theorem kzg_quotient_witness_eval
    {G : Type*} [AddCommGroup G]
    (gen S0 S1 : G) (c1 c2 tau z : ℤ)
    (h0 : S0 = gen) (h1 : S1 = tau • gen) :
    (c1 + c2 * z) • S0 + c2 • S1 = ((c1 + c2 * z) + c2 * tau) • gen := by
  rw [h0, h1, ← mul_zsmul, ← add_zsmul]
