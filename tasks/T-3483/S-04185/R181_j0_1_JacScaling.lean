import Mathlib.Tactic.Ring

namespace R181_j0_1

def jac_j0 (b X Y Z : ℤ) : ℤ := Y ^ 2 - X ^ 3 - b * Z ^ 6

/-- Weighted projective scaling invariance of j=0 Jacobian coordinates:
    scaling (X, Y, Z) -> (lam^2 * X, lam^3 * Y, lam * Z) scales the curve equation by lam^6. -/
theorem jac_j0_scaling_invariance (b X Y Z lam : ℤ) :
    jac_j0 b (lam ^ 2 * X) (lam ^ 3 * Y) (lam * Z) = lam ^ 6 * jac_j0 b X Y Z := by
  unfold jac_j0
  ring

end R181_j0_1
