import Mathlib.Tactic

namespace ECDLP.R293

/-- NAF non-adjacency recoding invariant: every odd integer `4*q + 3` or `4*q + 1` yields an even next quotient. -/
theorem naf_carry_invariant (q : ℤ) :
    (4 * q + 3 = 2 * (2 * q + 2) + (-1)) ∧ (4 * q + 1 = 2 * (2 * q) + 1) := by
  constructor <;> ring

end ECDLP.R293
