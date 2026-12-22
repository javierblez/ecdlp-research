import Mathlib.Tactic

namespace ECDLP.R280

/-- Randomized multi-signature BLS batch verification linearity:
    `a1 • S1 + a2 • S2 = (a1 * d1) • H1 + (a2 * d2) • H2`. -/
theorem bls_random_batch {G : Type*} [AddCommGroup G]
    (H1 H2 S1 S2 : G) (d1 d2 a1 a2 : ℤ)
    (h1 : S1 = d1 • H1) (h2 : S2 = d2 • H2) :
    a1 • S1 + a2 • S2 = (a1 * d1) • H1 + (a2 * d2) • H2 := by
  rw [h1, h2, ← mul_zsmul, ← mul_zsmul]

end ECDLP.R280
