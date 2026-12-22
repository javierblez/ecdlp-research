import Mathlib.Tactic

namespace J0HasseCubicExt

theorem hasse_cubic_ext_order {R : Type*} [CommRing R] (p t : R) :
    p ^ 3 + 1 - (t ^ 3 - 3 * p * t) =
    (p + 1 - t) * (p ^ 2 - p + 1 + t * (p + 1) + t ^ 2) := by
  ring

end J0HasseCubicExt
