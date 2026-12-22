import Mathlib.Tactic

namespace ECDLP.R259

/-- Exact Pollard's rho discrete-log recovery modulo `n`:
    given `(a1 - a2) + (b1 - b2) * d = m * n` and `b_inv * (b1 - b2) = 1 + q * n`,
    we recover `d + b_inv * (a1 - a2) = (b_inv * m - q * d) * n`. -/
theorem pollard_dlog_mod_n {R : Type*} [CommRing R]
    (a1 b1 a2 b2 d b_inv m q n : R)
    (hcong : (a1 - a2) + (b1 - b2) * d = m * n)
    (hinv : b_inv * (b1 - b2) = 1 + q * n) :
    d + b_inv * (a1 - a2) = (b_inv * m - q * d) * n := by
  linear_combination b_inv * hcong - d * hinv

end ECDLP.R259
