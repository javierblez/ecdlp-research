import Mathlib.Tactic

namespace ECDLP.R264

/-- Scalar Schnorr witness and nonce extraction from a forked transcript pair
    `s1 = k + e1 * d`, `s2 = k + e2 * d`. -/
theorem schnorr_scalar_extract {R : Type*} [CommRing R]
    (k d e1 e2 s1 s2 : R)
    (h1 : s1 = k + e1 * d)
    (h2 : s2 = k + e2 * d) :
    (s1 - s2 = (e1 - e2) * d) ∧ (k * (e1 - e2) = e1 * s2 - e2 * s1) := by
  refine ⟨?_, ?_⟩
  · linear_combination h1 - h2
  · linear_combination e2 * h1 - e1 * h2

end ECDLP.R264
