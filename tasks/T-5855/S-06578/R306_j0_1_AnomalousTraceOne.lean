import Mathlib.Tactic

namespace ECDLP.R306J0

/-- Anomalous curve characterization `#E(F_p) = p <-> t = 1` and `j = 0` CM constraint `4*p - 1 = 3*y^2`. -/
theorem j0_anomalous_trace_one {R : Type*} [CommRing R] (p t y : R) :
    (p + 1 - t = p ↔ t = 1) ∧
    (4 * p - t ^ 2 = 3 * y ^ 2 → t = 1 → 4 * p - 1 = 3 * y ^ 2) := by
  constructor
  · constructor
    · intro h; linear_combination -h
    · intro h; linear_combination -h
  · intro hcm ht
    rw [ht] at hcm
    linear_combination hcm

end ECDLP.R306J0
