import Mathlib.Tactic

namespace ECDLP.R292

/-- Exact Montgomery REDC congruence: `u * Rad = T + m * N` implies `u ≡ T * R_inv (mod N)`. -/
theorem mont_redc_congruence {R : Type*} [CommRing R]
    (Rad R_inv N q T m u : R)
    (hinv : Rad * R_inv = 1 + q * N)
    (hredc : u * Rad = T + m * N) :
    u - T * R_inv = N * (m * R_inv - u * q) := by
  linear_combination R_inv * hredc - u * hinv

end ECDLP.R292
