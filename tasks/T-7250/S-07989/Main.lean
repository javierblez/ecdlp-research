import Mathlib

theorem digit_lift {G : Type*} [AddCommGroup G] (P Q : G) (k k0 k1 q : ℤ)
    (hQ : Q = k • P) (hk : k = k0 + q * k1) : Q - k0 • P = k1 • (q • P) := by
  subst hQ
  subst hk
  rw [add_smul, ← mul_smul, mul_comm k1 q]
  abel
