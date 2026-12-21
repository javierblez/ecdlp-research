import Mathlib

namespace EcdlpJ0

/-- On y^2 = x^3 + b, the Jacobian doubling Y-numerator is the 4-division
polynomial factor x^6 + 20*b*x^3 - 8*b^2. -/
theorem doubling_y_numerator_eq (R : Type*) [CommRing R] (x y b : R)
    (h : y^2 = x^3 + b) :
    3 * x^2 * (12 * x * y^2 - 9 * x^4) - 8 * y^4 = x^6 + 20 * b * x^3 - 8 * b^2 := by
  have hy4 : y^4 = (x^3 + b)^2 := by
    calc
      y^4 = (y^2)^2 := by ring
      _ = (x^3 + b)^2 := by rw [h]
  rw [hy4, h]
  ring

/-- Completed-square identity for the 4-division polynomial factor. -/
theorem completed_square_eq (R : Type*) [CommRing R] (x b : R) :
    (x^3 + 10 * b)^2 - 108 * b^2 = x^6 + 20 * b * x^3 - 8 * b^2 := by
  ring

/-- G_3 invariance: the 4-division polynomial factor is invariant under any
order-3 automorphism scaling x by omega with omega^3 = 1. -/
theorem four_div_poly_g3_invariant (R : Type*) [CommRing R] (x b omega : R)
    (homega : omega^3 = 1) :
    (omega * x)^6 + 20 * b * (omega * x)^3 - 8 * b^2 =
      x^6 + 20 * b * x^3 - 8 * b^2 := by
  have h6 : omega^6 = 1 := by
    rw [show (6 : Nat) = 3 * 2 by norm_num, pow_mul, homega]
    norm_num
  rw [mul_pow, mul_pow, h6, homega]
  ring

end EcdlpJ0
