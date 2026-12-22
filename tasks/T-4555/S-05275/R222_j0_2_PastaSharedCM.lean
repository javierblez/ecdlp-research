import Mathlib.Tactic

namespace J0PastaSharedCM

theorem pasta_shared_cm_norm {R : Type*} [CommRing R]
    (p q t y : R) (hq : q = p + 1 - t) (hcm : 4 * p - t ^ 2 = 3 * y ^ 2) :
    4 * q - (2 - t) ^ 2 = 3 * y ^ 2 := by
  rw [hq]
  linear_combination hcm

end J0PastaSharedCM
