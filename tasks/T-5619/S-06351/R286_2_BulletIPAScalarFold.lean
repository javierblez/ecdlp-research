import Mathlib.Tactic

namespace ECDLP.R286

/-- Bulletproofs IPA inner-product scalar folding identity. -/
theorem bullet_ipa_scalar_fold (a1 a2 b1 b2 u v : ℤ) :
    (u * a1 + v * a2) * (v * b1 + u * b2) =
      (u * v) * (a1 * b1 + a2 * b2) + u ^ 2 * (a1 * b2) + v ^ 2 * (a2 * b1) := by
  ring

end ECDLP.R286
