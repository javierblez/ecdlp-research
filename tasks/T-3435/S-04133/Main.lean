import Mathlib

theorem pedersen_dlog_extraction {G : Type*} [AddCommGroup G] (P H : G) (m1 m2 r1 r2 inv q n : ℤ)
    (hrel : (m1 - m2) • P = (r2 - r1) • H) (hinv : (r2 - r1) * inv = 1 + n * q)
    (hH : n • H = 0) : ((m1 - m2) * inv) • P = H := by
  calc ((m1 - m2) * inv) • P = inv • ((m1 - m2) • P) := by rw [mul_comm (m1 - m2) inv, mul_smul]
    _ = inv • ((r2 - r1) • H) := by rw [hrel]
    _ = ((r2 - r1) * inv) • H := by rw [mul_comm (r2 - r1) inv, mul_smul]
    _ = (1 + n * q) • H := by rw [hinv]
    _ = H := by rw [add_smul, one_smul, mul_comm n q, mul_smul, hH, smul_zero, add_zero]
