import Mathlib

theorem naf_halving_step {G : Type*} [AddCommGroup G]
    (P : G) (q d k : ℤ) (h : 2 * q + d = k) :
    (2 : ℤ) • (q • P) + d • P = k • P := by
  calc
    (2 : ℤ) • (q • P) + d • P = (2 * q) • P + d • P := by rw [mul_zsmul]
    _ = (2 * q + d) • P := by rw [add_zsmul]
    _ = k • P := by rw [h]
