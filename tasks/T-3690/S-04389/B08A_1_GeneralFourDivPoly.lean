import Mathlib.Tactic.Ring

namespace B08A_1

/-- The 4-division polynomial factor `ψ_4(x, y) / (4*y)` for arbitrary short Weierstrass curves
    `y^2 = x^3 + a*x + b`. -/
def psi4Factor {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 6 + 5 * a * x ^ 4 + 20 * b * x ^ 3 - 5 * a ^ 2 * x ^ 2 - 4 * a * b * x - 8 * b ^ 2 - a ^ 3

/-- On any short Weierstrass curve `y^2 = x^3 + a*x + b`, the Jacobian doubling Y-numerator
    `(3x^2 + a) * (12*x*y^2 - (3x^2 + a)^2) - 8*y^4` simplifies identically to `psi4Factor a b x`. -/
theorem sw_double_y_eq_psi4Factor {R : Type*} [CommRing R] (a b x y : R)
    (h : y ^ 2 = x ^ 3 + a * x + b) :
    (3 * x ^ 2 + a) * (12 * x * y ^ 2 - (3 * x ^ 2 + a) ^ 2) - 8 * y ^ 4 = psi4Factor a b x := by
  unfold psi4Factor
  have hy4 : y ^ 4 = (x ^ 3 + a * x + b) ^ 2 := by
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (x ^ 3 + a * x + b) ^ 2 := by rw [h]
  rw [h, hy4]
  ring

/-- Exact `j = 1728` (`b = 0`) 4-division factorization:
    `psi4Factor a 0 x = (x^2 - a) * (x^4 + 6*a*x^2 + a^2)`. -/
theorem psi4Factor_j1728 {R : Type*} [CommRing R] (a x : R) :
    psi4Factor a 0 x = (x ^ 2 - a) * (x ^ 4 + 6 * a * x ^ 2 + a ^ 2) := by
  unfold psi4Factor
  ring

end B08A_1
