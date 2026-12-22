import Mathlib.Tactic

namespace Fp12BrahmaguptaNorm

theorem brahmagupta_norm_mul {R : Type*} [CommRing R] (v a b c d : R) :
    (a ^ 2 - v * b ^ 2) * (c ^ 2 - v * d ^ 2) =
    (a * c + v * b * d) ^ 2 - v * (a * d + b * c) ^ 2 := by
  ring

end Fp12BrahmaguptaNorm
