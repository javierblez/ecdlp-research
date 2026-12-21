import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R133.3: Unimodular Lattice Shear Determinant Invariance
Over any commutative ring `R`, applying a unimodular size-reduction shear
`(v1, v2) |-> (v1, v2 - mu * v1)` preserves the 2x2 lattice determinant `a * d - b * c`.
-/

theorem unimodular_shear_det_invariant
    {R : Type*} [CommRing R] (a b c d mu : R) :
    a * (d - mu * b) - b * (c - mu * a) = a * d - b * c := by
  ring
