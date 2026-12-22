import Mathlib.Tactic

namespace MontgomeryREDCDiv

theorem montgomery_redc_exact {R : Type*} [CommRing R]
    (Rad Rinv N n' t m q : R)
    (hbez : Rad * Rinv - N * n' = 1)
    (hm : m = t * n' - q * Rad) :
    t + m * N = Rad * (t * Rinv - q * N) := by
  rw [hm]
  linear_combination -t * hbez

end MontgomeryREDCDiv
