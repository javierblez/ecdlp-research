import Mathlib.Tactic

namespace ECDLP.R292

/-- Montgomery domain additive and squaring homomorphism identities. -/
theorem mont_add_square {R : Type*} [CommRing R] (Rad a b : R) :
    (a * Rad + b * Rad = (a + b) * Rad) ∧ ((a * Rad) * (a * Rad) = a ^ 2 * Rad ^ 2) := by
  constructor <;> ring

end ECDLP.R292
