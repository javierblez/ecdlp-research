import Mathlib.Tactic

namespace J0Fp2ComplexSqr

theorem fp2_2m_complex_sqr {R : Type*} [CommRing R] (a b : R) :
    (a + b) * (a - b) = a ^ 2 - b ^ 2 ∧
    (a + b) ^ 2 - a ^ 2 - b ^ 2 = 2 * a * b := by
  constructor <;> ring

end J0Fp2ComplexSqr
