import Mathlib.Tactic

namespace MontgomeryREDCRound

theorem montgomery_r_roundtrip {R : Type*} [CommRing R]
    (Rad Rinv N n' a : R) (hbez : Rad * Rinv - N * n' = 1) :
    (a * Rad) * Rinv - a = (a * n') * N := by
  linear_combination a * hbez

end MontgomeryREDCRound
