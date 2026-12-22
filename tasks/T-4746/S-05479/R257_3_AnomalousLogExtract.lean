import Mathlib.Tactic

namespace ECDLP.R257

/-- Anomalous ECDLP discrete-log extraction modulo `p`:
    given `uQ - k * uP = m * p` and `uP_inv * uP = 1 + q * p`,
    we recover `uP_inv * uQ - k = (uP_inv * m + q * k) * p`. -/
theorem smart_anomalous_log_extract {R : Type*} [CommRing R]
    (p uP uQ uP_inv k m q : R)
    (hlog : uQ - k * uP = m * p)
    (hinv : uP_inv * uP = 1 + q * p) :
    uP_inv * uQ - k = (uP_inv * m + q * k) * p := by
  linear_combination uP_inv * hlog + k * hinv

end ECDLP.R257
