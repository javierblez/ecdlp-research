import Mathlib.Tactic

namespace ECDLP.R284J0

/-- Exact quadratic-extension group-order factorization `#E(F_{p^2}) = #E(F_p) * #E'(F_p)`:
    `(p + 1 - t) * (p + 1 + t) = p^2 + 1 - (t^2 - 2*p)`. -/
theorem j0_frob_fp2_order_factor {R : Type*} [CommRing R]
    (p t : R) :
    (p + 1 - t) * (p + 1 + t) = p ^ 2 + 1 - (t ^ 2 - 2 * p) := by
  ring

end ECDLP.R284J0
