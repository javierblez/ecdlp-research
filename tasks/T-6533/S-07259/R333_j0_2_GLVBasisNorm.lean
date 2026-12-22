import Mathlib.Tactic

namespace ECDLP.R333J0

/-- Exact Babai rounding residual congruence for GLV lattice basis `(a1, b1), (a2, b2)`. -/
theorem j0_glv_babai_residual (k c1 c2 a1 b1 a2 b2 lam : ℤ) :
    (k - c1 * a1 - c2 * a2) + (-c1 * b1 - c2 * b2) * lam =
      k - c1 * (a1 + b1 * lam) - c2 * (a2 + b2 * lam) := by
  ring

end ECDLP.R333J0
