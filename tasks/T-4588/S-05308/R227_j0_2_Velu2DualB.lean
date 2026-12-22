import Mathlib.Tactic

namespace Velu2DualB

theorem velu_2isogeny_dual_b {R : Type*} [CommRing R] (a b : R) :
    (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b := by
  ring

end Velu2DualB
