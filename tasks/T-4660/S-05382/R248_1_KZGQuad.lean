import Mathlib.Tactic

namespace KZGQuadQuotient

theorem kzg_quad_remainder_factor {R : Type*} [CommRing R] (a0 a1 a2 s z : R) :
    (a0 + a1 * s + a2 * s ^ 2) - (a0 + a1 * z + a2 * z ^ 2) =
    (s - z) * (a1 + a2 * (s + z)) := by
  ring

end KZGQuadQuotient
