import Mathlib.Tactic

namespace J0Fp2NormMul

theorem fp2_norm_multiplicative {R : Type*} [CommRing R] (a b c d : R) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) =
    (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  ring

end J0Fp2NormMul
