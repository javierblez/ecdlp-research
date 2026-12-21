import Mathlib

namespace R96_1_MixedAddSpec

/-- Exact `Z2 = 1` mixed Jacobian-affine coordinate specialization over any `CommRing`:
eliminates `Z2^2`, `Z2^3`, `X1*Z2^2`, `Y1*Z2^3`, and `Z1*Z2` multiplications. -/
theorem mixed_add_z2_one_spec {R : Type*} [CommRing R] (X1 Y1 Z1 : R) :
    X1 * (1 : R) ^ 2 = X1 ∧ Y1 * (1 : R) ^ 3 = Y1 ∧ Z1 * (1 : R) = Z1 := by
  refine ⟨by ring, by ring, by ring⟩

/-- Mixed addition `Z`-coordinate simplification: `(Z1 * 1) * H = Z1 * H`. -/
theorem mixed_add_z3_formula {R : Type*} [CommRing R] (Z1 H : R) :
    (Z1 * (1 : R)) * H = Z1 * H := by
  ring

end R96_1_MixedAddSpec
