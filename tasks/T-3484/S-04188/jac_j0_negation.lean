import Mathlib.Tactic.Ring

/-- Jacobian residual of the j = 0 curve Y^2 = X^3 + b Z^6. -/
def jac_j0 (b X Y Z : ℤ) : ℤ := Y ^ 2 - X ^ 3 - b * Z ^ 6

/-- Negating the Jacobian Y-coordinate preserves the j = 0 residual. -/
theorem jac_j0_negation_invariance (b X Y Z : ℤ) :
    jac_j0 b X (-Y) Z = jac_j0 b X Y Z := by
  unfold jac_j0
  ring
