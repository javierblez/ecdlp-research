import Mathlib

theorem shamir_neg_one_zsmul {G : Type*} [AddCommGroup G] (P : G) :
    (-1 : ℤ) • P = -P := by
  simp
