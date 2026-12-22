import Mathlib.Tactic

namespace J0IsoScaleMap

theorem j0_iso_scale_map {R : Type*} [CommRing R]
    (c b x' y' : R) (hon : y' ^ 2 = x' ^ 3 + b) :
    (c ^ 3 * y') ^ 2 = (c ^ 2 * x') ^ 3 + c ^ 6 * b := by
  linear_combination c ^ 6 * hon

end J0IsoScaleMap
