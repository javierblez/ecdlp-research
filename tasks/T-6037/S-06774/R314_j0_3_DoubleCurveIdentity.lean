import Mathlib.Tactic

namespace ECDLP.R314J0

/-- Exact `j = 0` doubling curve polynomial identity `omega_2(x)^2 = phi_2(x)^3 + 64 * b * (x^3 + b)^3`. -/
theorem j0_double_curve_identity {R : Type*} [CommRing R] (x b : R) :
    (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) ^ 2 =
      (x ^ 4 - 8 * b * x) ^ 3 + 64 * b * (x ^ 3 + b) ^ 3 := by
  ring

end ECDLP.R314J0
