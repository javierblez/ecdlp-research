import Mathlib.Tactic

namespace ECDLP.R257

/-- Formal-group logarithm linearity for `[k]P` modulo `p^2`:
    given `tP = p * uP`, `tQ = p * uQ`, and `tQ = k * tP + m * p^2`,
    we obtain `p * (uQ - k * uP - m * p) = 0`. -/
theorem smart_padic_scalar_log {R : Type*} [CommRing R]
    (p uP uQ tP tQ k m : R)
    (htP : tP = p * uP)
    (htQ : tQ = p * uQ)
    (hlin : tQ = k * tP + m * p ^ 2) :
    p * (uQ - k * uP - m * p) = 0 := by
  linear_combination hlin - htQ + k * htP

end ECDLP.R257
