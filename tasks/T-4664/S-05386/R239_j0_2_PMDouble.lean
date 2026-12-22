import Mathlib.Tactic

namespace PseudoMersenneDouble

theorem pseudo_mersenne_two_step {R : Type*} [CommRing R] (Rad c x2 x1 x0 : R) :
    (x2 * Rad ^ 2 + x1 * Rad + x0) - (c ^ 2 * x2 + c * x1 + x0) =
    (x2 * Rad + x2 * c + x1) * (Rad - c) := by
  ring

end PseudoMersenneDouble
