import Mathlib

theorem schnorr_batch_combination {G : Type*} [AddCommGroup G]
    (P R1 R2 Q1 Q2 : G) (ks1 ks2 kc1 kc2 a1 a2 : ℤ)
    (h1 : ks1 • P = R1 + kc1 • Q1) (h2 : ks2 • P = R2 + kc2 • Q2) :
    (a1 * ks1 + a2 * ks2) • P = (a1 • R1 + a2 • R2) + ((a1 * kc1) • Q1 + (a2 * kc2) • Q2) := by
  rw [add_smul, mul_smul, mul_smul, h1, h2, smul_add, smul_add, mul_smul, mul_smul]
  abel
