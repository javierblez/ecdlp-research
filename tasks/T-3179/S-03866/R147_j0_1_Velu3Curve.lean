import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R147_j0.1: Exact Velu 3-Isogeny Curve-Membership Identity on j=0 Curves
Over any commutative ring `R`, if `y^2 = x^3 + b`, then the Vélu 3-isogeny
`X = (x^3 + 4b)/x^2, Y = y*(x^3 - 8b)/x^3` maps `E_b` onto `E_{-27b}`:
`(x^3 + 4b)^3 - 27*b*x^6 = y^2 * (x^3 - 8b)^2`.
-/

theorem velu_3isogeny_j0_curve_eq {R : Type*} [CommRing R] (b x y : R)
    (hcur : y ^ 2 = x ^ 3 + b) :
    (x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6 = y ^ 2 * (x ^ 3 - 8 * b) ^ 2 := by
  calc (x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6
      = (x ^ 3 + b) * (x ^ 3 - 8 * b) ^ 2 := by ring
    _ = y ^ 2 * (x ^ 3 - 8 * b) ^ 2 := by rw [hcur]
