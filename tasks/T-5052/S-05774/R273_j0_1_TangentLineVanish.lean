import Mathlib.Tactic

namespace ECDLP.R273J0

/-- Miller doubling tangent line `L_{T,T}(X, Y) = 2*y*(Y - y) - 3*x^2*(X - x)` on `y^2 = x^3 + b`
    vanishes at `T = (x, y)` and at `-2T = (x2, -y2)`. -/
theorem j0_miller_tangent_vanish {R : Type*} [CommRing R]
    (x y x2 y2 : R)
    (htan : 2 * y * (y2 + y) = 3 * x ^ 2 * (x - x2)) :
    (2 * y * (y - y) - 3 * x ^ 2 * (x - x) = 0) ∧
    (2 * y * (-y2 - y) - 3 * x ^ 2 * (x2 - x) = 0) := by
  refine ⟨by ring, ?_⟩
  linear_combination -htan

end ECDLP.R273J0
