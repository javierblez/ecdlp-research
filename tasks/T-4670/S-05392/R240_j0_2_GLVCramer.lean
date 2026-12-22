import Mathlib.Tactic

namespace J0GLVCramer

theorem glv_cramer_det {R : Type*} [CommRing R] (k a1 b1 a2 b2 : R) :
    (b2 * k) * a1 + (-b1 * k) * a2 = (a1 * b2 - a2 * b1) * k ∧
    (b2 * k) * b1 + (-b1 * k) * b2 = 0 := by
  constructor <;> ring

end J0GLVCramer
