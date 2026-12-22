import Mathlib.Tactic

namespace J0QuadTwistMap

theorem j0_quad_twist_map {R : Type*} [CommRing R]
    (d b x' y' : R) (hon : d * y' ^ 2 = x' ^ 3 + b) :
    (d ^ 2 * y') ^ 2 = (d * x') ^ 3 + d ^ 3 * b := by
  linear_combination d ^ 3 * hon

end J0QuadTwistMap
