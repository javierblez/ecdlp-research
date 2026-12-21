import Mathlib

namespace EcdlpEdwards

/-- Twisted Edwards residual `a*x^2 + y^2 - (1 + d*x^2*y^2)` over `Int`. -/
def ed_eq (a d x y : ℤ) : ℤ :=
  a * x^2 + y^2 - (1 + d * x^2 * y^2)

/-- The point `(0, -1)` lies on every twisted Edwards curve over `Int`. -/
theorem edwards_two_torsion_on_curve (a d : ℤ) :
    ed_eq a d 0 (-1) = 0 := by
  unfold ed_eq
  ring

end EcdlpEdwards
