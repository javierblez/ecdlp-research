import Mathlib.Tactic.Ring

namespace R182_j0_1

def psi3_j0 (b x : ℤ) : ℤ := 3 * x ^ 4 + 12 * b * x

/-- Exact algebraic factorization of the j=0 3-division polynomial psi_3(x) = 3*x*(x^3 + 4*b),
    showing x = 0 always gives a 3-torsion x-coordinate (y^2 = b) and the remaining three
    x-coordinates satisfy x^3 = -4*b. -/
theorem psi3_j0_factorization (b x : ℤ) :
    psi3_j0 b x = 3 * x * (x ^ 3 + 4 * b) := by
  unfold psi3_j0
  ring

end R182_j0_1
