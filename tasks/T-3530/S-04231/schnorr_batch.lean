import Mathlib

/-- Weighted combination of two Schnorr verification equations. -/
theorem schnorr_batch_verify_two {G : Type*} [AddCommGroup G]
    (G0 R1 R2 Y1 Y2 : G) (s1 s2 e1 e2 w1 w2 : ℤ)
    (h1 : s1 • G0 = R1 + e1 • Y1) (h2 : s2 • G0 = R2 + e2 • Y2) :
    (w1 * s1 + w2 * s2) • G0 =
      (w1 • R1 + w2 • R2) + ((w1 * e1) • Y1 + (w2 * e2) • Y2) := by
  rw [add_smul, mul_smul, mul_smul, h1, h2, smul_add, smul_add, mul_smul, mul_smul]
  abel
