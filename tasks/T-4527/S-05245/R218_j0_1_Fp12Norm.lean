import Mathlib.Tactic

namespace Fp12ConjugateNorm

theorem fp12_conjugate_norm {R : Type*} [CommRing R] (v a b : R) :
    (a + b) * (a - b) = a ^ 2 - b ^ 2 ∧
    (a * a - v * b * b) = a ^ 2 - v * b ^ 2 := by
  constructor <;> ring

end Fp12ConjugateNorm
