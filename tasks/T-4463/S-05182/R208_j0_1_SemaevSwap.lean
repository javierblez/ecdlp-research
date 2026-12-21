import Mathlib.Tactic.Ring

namespace R208_j0_1

def f3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3 +
  (x1 * x2) ^ 2 - 4 * b * (x1 + x2)

/-- Transposition symmetry f3(x1, x2, x3) = f3(x2, x1, x3) of the Semaev 3rd summation
    polynomial for j=0 elliptic curves y^2 = x^3 + b over any CommRing. -/
theorem semaev_f3_swap {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    f3 b x1 x2 x3 = f3 b x2 x1 x3 := by
  unfold f3
  ring

end R208_j0_1
