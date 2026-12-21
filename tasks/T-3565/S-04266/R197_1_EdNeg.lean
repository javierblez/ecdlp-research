import Mathlib.Tactic.Ring

namespace R197_1

def ed_eq (a d x y : ℤ) : ℤ := a * x ^ 2 + y ^ 2 - (1 + d * x ^ 2 * y ^ 2)

/-- Point negation (-x, y) preserves the twisted Edwards curve equation a*x^2 + y^2 = 1 + d*x^2*y^2. -/
theorem edwards_negation_preserves_curve (a d x y : ℤ) :
    ed_eq a d (-x) y = ed_eq a d x y := by
  unfold ed_eq
  ring

end R197_1
