import Mathlib.Tactic.Ring

namespace R213_j0_3

/-- Neutral element (0, 1) and order-2 point (0, -1) lie on every twisted Edwards curve
    a*x^2 + y^2 = 1 + d*x^2*y^2 over any CommRing. -/
theorem edwards_neutral_order2 {R : Type*} [CommRing R] (a d : R) :
    a * 0 ^ 2 + (1 : R) ^ 2 = 1 + d * 0 ^ 2 * 1 ^ 2 ∧
    a * 0 ^ 2 + (-1 : R) ^ 2 = 1 + d * 0 ^ 2 * (-1) ^ 2 := by
  constructor <;> ring

end R213_j0_3
