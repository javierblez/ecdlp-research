import Mathlib.Tactic

namespace ECDLP.R292

/-- Exact Montgomery multiplication closure: `MontMul(a*Rad, b*Rad) ≡ (a * b) * Rad (mod N)`. -/
theorem mont_mul_preserve {R : Type*} [CommRing R]
    (Rad R_inv N q a b m c : R)
    (hinv : Rad * R_inv = 1 + q * N)
    (hmul : c * Rad = (a * Rad) * (b * Rad) + m * N) :
    c - (a * b) * Rad = N * (m * R_inv - (c - (a * b) * Rad) * q) := by
  linear_combination R_inv * hmul - (c - a * b * Rad) * hinv

end ECDLP.R292
