import Mathlib.Tactic

namespace ECDLP.R262J0

/-- Miller's loop tangent-line divisor vanishing at `T` and `-2*T` on j=0 curves `y^2 = x^3 + b`:
    with `L_tan(x, y) = 2*yT*(y - yT) - 3*xT^2*(x - xT)`, `2*yT*lam = 3*xT^2`,
    and `y2 = lam*(xT - x2) - yT`, we have `L_tan(xT, yT) = 0` and `L_tan(x2, -y2) = 0`. -/
theorem miller_tangent_divisor_zeros {R : Type*} [CommRing R]
    (xT yT x2 y2 lam : R)
    (hlam : 2 * yT * lam = 3 * xT ^ 2)
    (hy2 : y2 = lam * (xT - x2) - yT) :
    (2 * yT * (yT - yT) - 3 * xT ^ 2 * (xT - xT) = 0) ∧
    (2 * yT * (-y2 - yT) - 3 * xT ^ 2 * (x2 - xT) = 0) := by
  refine ⟨by ring, ?_⟩
  linear_combination -2 * yT * hy2 - (xT - x2) * hlam

end ECDLP.R262J0
