import Mathlib.Tactic

namespace J0GLVBabaiShift

theorem glv_babai_mod_shift {R : Type*} [CommRing R]
    (k c1 c2 a1 b1 a2 b2 lam : R) :
    (k - (c1 * a1 + c2 * a2)) + (-c1 * b1 - c2 * b2) * lam =
    k - c1 * (a1 + b1 * lam) - c2 * (a2 + b2 * lam) := by
  ring

end J0GLVBabaiShift
