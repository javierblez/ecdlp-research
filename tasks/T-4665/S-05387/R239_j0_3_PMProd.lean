import Mathlib.Tactic

namespace PseudoMersenneProd

theorem pseudo_mersenne_limb_prod {R : Type*} [CommRing R] (Rad c a1 a0 b1 b0 : R) :
    (a1 * Rad + a0) * (b1 * Rad + b0) -
    (a1 * b1 * c ^ 2 + (a1 * b0 + a0 * b1) * c + a0 * b0) =
    (a1 * b1 * (Rad + c) + a1 * b0 + a0 * b1) * (Rad - c) := by
  ring

end PseudoMersenneProd
