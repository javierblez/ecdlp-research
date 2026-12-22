import Mathlib.Tactic

namespace ECDLP.R304J0

/-- Exact 3-torsion kernel `(0, ±y0)` (`y0^2 = b`) on `j = 0` curves `y^2 = x^3 + b` has horizontal tangent `3*0^2 = 0`. -/
theorem j0_velu_3torsion_kernel {R : Type*} [CommRing R]
    (y0 b : R) (hy0 : y0 ^ 2 = b) :
    (y0 ^ 2 = (0 : R) ^ 3 + b) ∧ ((-y0) ^ 2 = (0 : R) ^ 3 + b) ∧ (3 * (0 : R) ^ 2 = 0) := by
  refine ⟨by linear_combination hy0, by linear_combination hy0, by ring⟩

end ECDLP.R304J0
