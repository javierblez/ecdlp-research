import Mathlib.Tactic

namespace ECDLP.R273

/-- Bulletproofs IPA scalar inner-product folding with cross terms `L = a1*b2`, `R = a2*b1`. -/
theorem ipa_scalar_cross {R : Type*} [CommRing R]
    (a1 a2 b1 b2 u v : R) :
    (u * a1 + v * a2) * (v * b1 + u * b2) =
      (u * v) * (a1 * b1 + a2 * b2) + u ^ 2 * (a1 * b2) + v ^ 2 * (a2 * b1) := by
  ring

end ECDLP.R273
