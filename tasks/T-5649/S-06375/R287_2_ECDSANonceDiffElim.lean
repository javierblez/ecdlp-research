import Mathlib.Tactic

namespace ECDLP.R287

/-- Two-signature ECDSA private-key elimination and reused-nonce key recovery equation. -/
theorem ecdsa_nonce_diff_elim {R : Type*} [CommRing R]
    (s1 s2 k1 k2 h1 h2 r1 r2 d : R)
    (h_eq1 : s1 * k1 = h1 + r1 * d)
    (h_eq2 : s2 * k2 = h2 + r2 * d) :
    ((s1 * r2) * k1 - (s2 * r1) * k2 = h1 * r2 - h2 * r1) ∧
    (r1 = r2 → k1 = k2 → (s1 - s2) * k1 = h1 - h2) := by
  refine ⟨by linear_combination r2 * h_eq1 - r1 * h_eq2, ?_⟩
  intro hr hk
  subst hr hk
  linear_combination h_eq1 - h_eq2

end ECDLP.R287
