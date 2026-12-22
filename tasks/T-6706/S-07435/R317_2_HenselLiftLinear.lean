import Mathlib.Tactic

namespace ECDLP.R317

/-- Exact Hensel-lift Newton remainder modulo `p^2` for Weierstrass cubic `x^3 + A*x + B`. -/
theorem hensel_lift_linear (x A B p u : ℤ) :
    ((x + p * u) ^ 3 + A * (x + p * u) + B) - (x ^ 3 + A * x + B + p * u * (3 * x ^ 2 + A)) =
      p ^ 2 * u ^ 2 * (3 * x + p * u) := by
  ring

end ECDLP.R317
