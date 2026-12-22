import Mathlib.Tactic

namespace ECDLP.R303J0

/-- Exception-free completeness of Renes-Costello-Batina `j = 0` doubling at infinity `(0:Y:0)` and 2-torsion `(X:0:Z)`. -/
theorem j0_rcb_infinity_and_2torsion {R : Type*} [CommRing R] (X Y Z b : R) :
    (2 * 0 * Y * (Y ^ 2 - 9 * b * 0 ^ 2) = 0 ∧
     Y ^ 4 + 18 * b * Y ^ 2 * 0 ^ 2 - 27 * b ^ 2 * 0 ^ 4 = Y ^ 4 ∧
     8 * Y ^ 3 * 0 = 0) ∧
    (2 * X * 0 * (0 ^ 2 - 9 * b * Z ^ 2) = 0 ∧
     0 ^ 4 + 18 * b * 0 ^ 2 * Z ^ 2 - 27 * b ^ 2 * Z ^ 4 = -27 * b ^ 2 * Z ^ 4 ∧
     8 * 0 ^ 3 * Z = 0) := by
  refine ⟨⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩⟩

end ECDLP.R303J0
