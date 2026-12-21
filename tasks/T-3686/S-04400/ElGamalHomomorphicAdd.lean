import Mathlib

theorem elgamal_ec_homomorphic_add {G : Type*} [AddCommGroup G]
    (G0 Y M1 M2 : G) (k1 k2 : ℤ) :
    k1 • G0 + k2 • G0 = (k1 + k2) • G0 ∧
      (M1 + k1 • Y) + (M2 + k2 • Y) = (M1 + M2) + (k1 + k2) • Y := by
  constructor
  · rw [add_zsmul]
  · rw [add_zsmul]
    abel
