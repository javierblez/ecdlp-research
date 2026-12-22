import Mathlib.Tactic

namespace ECDLP.R281J0

/-- Determinant of the orthogonal Eisenstein GLV lattice basis `((a, b), (-b, a - b))`
    equals the exact Eisenstein norm `a^2 - a*b + b^2`. -/
theorem j0_glv_lattice_det {R : Type*} [CommRing R]
    (a b : R) :
    a * (a - b) - b * (-b) = a ^ 2 - a * b + b ^ 2 := by
  ring

end ECDLP.R281J0
