import Mathlib.Tactic

namespace ECDLP.R334J0

/-- Exact 3-torsion inflection tangent multiplicity at `(0, +-c)` on `y^2 = x^3 + c^2`. -/
theorem j0_velu3_kernel_inflection {R : Type*} [CommRing R] (x c : R) :
    c ^ 2 - (x ^ 3 + c ^ 2) = -x ^ 3 := by
  ring

end ECDLP.R334J0
