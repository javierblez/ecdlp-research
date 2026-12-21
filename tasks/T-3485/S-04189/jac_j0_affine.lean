import Mathlib.Tactic.Ring

/-- Jacobian residual of the j = 0 curve Y^2 = X^3 + b Z^6. -/
def jac_j0 (b X Y Z : ℤ) : ℤ := Y ^ 2 - X ^ 3 - b * Z ^ 6

/-- At Z = 1 the Jacobian residual is the affine residual Y^2 - X^3 - b. -/
theorem jac_j0_affine_embed (b X Y : ℤ) :
    jac_j0 b X Y 1 = Y ^ 2 - X ^ 3 - b := by
  unfold jac_j0
  ring
