import Mathlib.Tactic

namespace ECDLP.R337J0

/-- Exact invariance of the Eisenstein norm under multiplication by `w`: `(a, b) -> (-b, a - b)`. -/
theorem j0_eisenstein_unit_norm {R : Type*} [CommRing R] (a b : R) :
    (-b) ^ 2 - (-b) * (a - b) + (a - b) ^ 2 = a ^ 2 - a * b + b ^ 2 := by
  ring

end ECDLP.R337J0
