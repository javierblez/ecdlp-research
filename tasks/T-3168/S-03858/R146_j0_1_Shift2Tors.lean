import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R146_j0.1: j=0 2-Torsion Shift to (0, 0) Form
Over any commutative ring `R`, if `r^3 + b = 0` and `y^2 = x^3 + b`, then
`y^2 = (x - r)^3 + 3*r*(x - r)^2 + 3*r^2*(x - r)`.
-/

theorem j0_2torsion_shift_form {R : Type*} [CommRing R] (r b x y : R)
    (hr : r ^ 3 + b = 0) (hcur : y ^ 2 = x ^ 3 + b) :
    y ^ 2 = (x - r) ^ 3 + 3 * r * (x - r) ^ 2 + 3 * r ^ 2 * (x - r) := by
  calc y ^ 2 = x ^ 3 + b := hcur
    _ = (x - r) ^ 3 + 3 * r * (x - r) ^ 2 + 3 * r ^ 2 * (x - r) + (r ^ 3 + b) := by ring
    _ = (x - r) ^ 3 + 3 * r * (x - r) ^ 2 + 3 * r ^ 2 * (x - r) + 0 := by rw [hr]
    _ = (x - r) ^ 3 + 3 * r * (x - r) ^ 2 + 3 * r ^ 2 * (x - r) := by ring
