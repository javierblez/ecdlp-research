import Mathlib.Tactic

namespace ECDLP.R293J0

/-- Unitary subgroup `a^2 - v*b^2 = 1` inversion-by-conjugation and squaring closure in `F_{p^{12}}`. -/
theorem j0_fp12_unitary_inv {R : Type*} [CommRing R]
    (a b w v : R) (hw : w ^ 2 = v) (hun : a ^ 2 - v * b ^ 2 = 1) :
    (a + b * w) * (a - b * w) = 1 ∧ (a + b * w) ^ 2 * (a - b * w) ^ 2 = 1 := by
  have h1 : (a + b * w) * (a - b * w) = 1 := by
    linear_combination -b ^ 2 * hw + hun
  refine ⟨h1, ?_⟩
  calc (a + b * w) ^ 2 * (a - b * w) ^ 2 = ((a + b * w) * (a - b * w)) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [h1]
    _ = 1 := by ring

end ECDLP.R293J0
