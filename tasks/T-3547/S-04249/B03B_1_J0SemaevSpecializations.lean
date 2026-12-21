import Mathlib.Tactic.Ring

namespace B03B_1

/-- Semaev's 3rd summation polynomial on `j = 0` curves `y^2 = x^3 + b`. -/
def f3_j0 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * ((x1 + x2) * (x1 * x2) + 2 * b) * x3 +
    ((x1 * x2) ^ 2 - 4 * b * (x1 + x2))

/-- Diagonal specialization `x1 = x2 = x`: `f3_j0(b, x, x, x3) = (x^4 - 8*b*x) - 4*(x^3 + b)*x3`,
    vanishing identically when `x3 = x([2]P)` on `y^2 = x^3 + b`. -/
theorem f3_j0_diagonal_doubling {R : Type*} [CommRing R] (b x x3 : R) :
    f3_j0 b x x x3 = (x ^ 4 - 8 * b * x) - 4 * (x ^ 3 + b) * x3 := by
  unfold f3_j0
  ring

/-- 3-torsion specialization `x3 = 0` (addition with `(0, ±√b)`):
    `f3_j0(b, x1, x2, 0) = (x1 * x2)^2 - 4 * b * (x1 + x2)`. -/
theorem f3_j0_at_three_torsion {R : Type*} [CommRing R] (b x1 x2 : R) :
    f3_j0 b x1 x2 0 = (x1 * x2) ^ 2 - 4 * b * (x1 + x2) := by
  unfold f3_j0
  ring

/-- Exact weight-8 sextic-twist homogeneity of `f3_j0` under `(b, x_i) ↦ (u^6 * b, u^2 * x_i)`. -/
theorem f3_j0_sextic_homogeneity {R : Type*} [CommRing R] (b u x1 x2 x3 : R) :
    f3_j0 (u ^ 6 * b) (u ^ 2 * x1) (u ^ 2 * x2) (u ^ 2 * x3) =
      u ^ 8 * f3_j0 b x1 x2 x3 := by
  unfold f3_j0
  ring

end B03B_1
