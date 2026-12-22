import Mathlib.Tactic

namespace ECDLP.R303

/-- Batch ECDLP random linear combination homomorphism preserving discrete-log extraction. -/
theorem ecdlp_batch_random_comb {G : Type*} [AddCommGroup G]
    (G0 Q1 Q2 : G) (d1 d2 a1 a2 dcomb : ℤ)
    (h1 : Q1 = d1 • G0) (h2 : Q2 = d2 • G0) (hc : dcomb = a1 * d1 + a2 * d2) :
    (a1 • Q1 + a2 • Q2 = dcomb • G0) ∧ ((dcomb - a1 * d1) • G0 = a2 • Q2) := by
  subst h1 h2 hc
  constructor
  · rw [add_zsmul, ← mul_zsmul, ← mul_zsmul]
  · rw [← mul_zsmul]; congr 1; ring

end ECDLP.R303
