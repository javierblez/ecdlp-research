import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R145_j0.1: Cyclotomic Subgroup G_{Phi_6} Free Conjugate Inversion
Over any commutative ring `R`, if `a^2 - v*b^2 = 1` and `w^2 = v`, then
`(a + b*w) * (a - b*w) = 1`.
-/

theorem fp12_unitary_conjugate_inv {R : Type*} [CommRing R] (a b v w : R)
    (hu : a ^ 2 - v * b ^ 2 = 1) (hw : w ^ 2 = v) :
    (a + b * w) * (a - b * w) = 1 := by
  calc (a + b * w) * (a - b * w) = a ^ 2 - w ^ 2 * b ^ 2 := by ring
    _ = a ^ 2 - v * b ^ 2 := by rw [hw]
    _ = 1 := hu
