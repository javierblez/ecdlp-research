import Mathlib.Tactic.Ring

namespace R179_j0_2

def hessian (d X Y Z : ℤ) : ℤ := X ^ 3 + Y ^ 3 + Z ^ 3 - 3 * d * X * Y * Z

/-- Negation swap involution on Hessian curves: -(X:Y:Z) = (Y:X:Z) preserves the cubic. -/
theorem hessian_negation_swap (d X Y Z : ℤ) :
    hessian d X Y Z = hessian d Y X Z := by
  unfold hessian
  ring

end R179_j0_2
