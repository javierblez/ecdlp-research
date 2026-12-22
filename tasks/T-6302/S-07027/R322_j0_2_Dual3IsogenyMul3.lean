import Mathlib.Tactic

namespace ECDLP.R322J0

/-- Exact dual 3-isogeny composition `phi_hat ∘ phi = [3]` matching the `j=0` multiplication-by-3 division polynomial `phi_3(x)`. -/
theorem j0_dual3_isogeny_mul3 {R : Type*} [CommRing R] (x b : R) :
    (x ^ 3 + 4 * b) ^ 3 - 108 * b * x ^ 6 =
      x * (3 * x * (x ^ 3 + 4 * b)) ^ 2 - 8 * (x ^ 3 + b) * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) := by
  ring

end ECDLP.R322J0
