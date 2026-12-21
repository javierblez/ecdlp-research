import Mathlib.Tactic.Ring

namespace R207_j0_2

/-- Composing two canonical degree-3 Velu isogenies scales b -> -27*b -> 3^6*b,
    landing on a sextically isomorphic curve over any CommRing. -/
theorem velu_3isog_dual_scale {R : Type*} [CommRing R] (b : R) :
    (-27 : R) * (-27 * b) = 3 ^ 6 * b := by
  ring

end R207_j0_2
