import Mathlib.Tactic

namespace ECDLP.R319J0

/-- Exact Cauchy/Desboves projective doubling formula on the `j=0` twisted Fermat cubic `U^3 + V^3 = d*W^3`. -/
theorem j0_fermat_doubling {R : Type*} [CommRing R]
    (U V W d : R) (h : U ^ 3 + V ^ 3 = d * W ^ 3) :
    (U * (U ^ 3 + 2 * V ^ 3)) ^ 3 + (-V * (2 * U ^ 3 + V ^ 3)) ^ 3 =
      d * (W * (U ^ 3 - V ^ 3)) ^ 3 := by
  linear_combination (U ^ 3 - V ^ 3) ^ 3 * h

end ECDLP.R319J0
