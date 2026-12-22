import Mathlib.Tactic

namespace PseudoMersenneStep

theorem pseudo_mersenne_fold {R : Type*} [CommRing R] (Rad c x_hi x_lo : R) :
    (x_hi * Rad + x_lo) - (c * x_hi + x_lo) = x_hi * (Rad - c) := by
  ring

end PseudoMersenneStep
