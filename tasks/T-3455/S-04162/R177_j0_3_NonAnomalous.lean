import Mathlib.Tactic.Linarith

namespace R177_j0_3

/-- Non-anomalous security barrier: trace t != 1 iff #E(F_p) = p + 1 - t != p,
    ruling out Smart's p-adic anomalous curve attack whenever t != 1. -/
theorem smart_non_anomalous_barrier (p t : ℤ) :
    t ≠ 1 ↔ p + 1 - t ≠ p := by
  constructor <;> intro h hbad <;> apply h <;> linarith

end R177_j0_3
