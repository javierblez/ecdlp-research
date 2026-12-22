import Mathlib.Tactic

namespace J0HasseQuadExt

theorem hasse_quad_ext_order {R : Type*} [CommRing R] (p t : R) :
    p ^ 2 + 1 - (t ^ 2 - 2 * p) = (p + 1 - t) * (p + 1 + t) := by
  ring

end J0HasseQuadExt
