import Mathlib.Tactic

namespace BulletproofIPABilinear

theorem ipa_bilinear_expansion {R : Type*} [CommRing R] (u v a1 a2 b1 b2 : R) :
    (u * a1 + v * a2) * (v * b1 + u * b2) =
    (u * v) * (a1 * b1 + a2 * b2) + u ^ 2 * (a1 * b2) + v ^ 2 * (a2 * b1) := by
  ring

end BulletproofIPABilinear
