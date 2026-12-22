import Mathlib.Tactic

namespace J0Psi3Factor

theorem j0_psi3_factor {R : Type*} [CommRing R] (b x : R) :
    3 * x ^ 4 + 12 * b * x = 3 * x * (x ^ 3 + 4 * b) := by
  ring

end J0Psi3Factor
