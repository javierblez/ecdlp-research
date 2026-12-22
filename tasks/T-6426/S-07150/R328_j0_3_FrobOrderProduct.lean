import Mathlib.Tactic

namespace ECDLP.R328J0

/-- Exact extension-field curve order divisibilities `#E(F_p) | #E(F_{p^2})` and `#E(F_p) | #E(F_{p^3})`. -/
theorem j0_frob_order_product {R : Type*} [CommRing R] (t p : R) :
    (p ^ 2 + 1 - (t ^ 2 - 2 * p) = (p + 1 - t) * (p + 1 + t)) ∧
    (p ^ 3 + 1 - (t ^ 3 - 3 * p * t) = (p + 1 - t) * (p ^ 2 - p + 1 + p * t + t + t ^ 2)) := by
  constructor <;> ring

end ECDLP.R328J0
