import Mathlib.Tactic

namespace ECDLP.R249J0

/-- Free conjugation inversion in the cyclotomic subgroup `G_{Phi_6}(F_{p^2})`:
    in `F_{p^12} = F_{p^6}[w] / (w^2 - v)`, if `w^2 = v` and `a^2 - v * b^2 = 1`,
    then `(a + b * w) * (a - b * w) = 1`. -/
theorem fp12_cyclotomic_conj_inv {R : Type*} [CommRing R]
    (a b w v : R)
    (hw2 : w ^ 2 = v)
    (hnorm : a ^ 2 - v * b ^ 2 = 1) :
    (a + b * w) * (a - b * w) = 1 := by
  linear_combination hnorm - b ^ 2 * hw2

end ECDLP.R249J0
