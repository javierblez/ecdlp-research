import Mathlib.Tactic

namespace J0EisensteinNormMul

theorem eisenstein_norm_mul {R : Type*} [CommRing R] (a b c d : R) :
    (a ^ 2 - a * b + b ^ 2) * (c ^ 2 - c * d + d ^ 2) =
    (a * c - b * d) ^ 2 - (a * c - b * d) * (a * d + b * c - b * d) +
    (a * d + b * c - b * d) ^ 2 := by
  ring

end J0EisensteinNormMul
