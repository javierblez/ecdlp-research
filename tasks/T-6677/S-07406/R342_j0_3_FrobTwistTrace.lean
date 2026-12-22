import Mathlib.Tactic

namespace ECDLP.R342J0

/-- Exact quadratic-extension curve order factorization `#E(F_{p^2}) = #E(F_p) * #E^t(F_p)`. -/
theorem j0_fp2_order_factor {R : Type*} [CommRing R] (p t : R) :
    p ^ 2 + 1 - (t ^ 2 - 2 * p) = (p + 1 - t) * (p + 1 + t) := by
  ring

end ECDLP.R342J0
