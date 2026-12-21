import Mathlib

theorem pohligHellmanDigitLift
    {G : Type*} [AddCommGroup G] (P Q : G) (k0 k1 q : ℕ)
    (hQ : Q = (k0 + k1 * q) • P) :
    Q - k0 • P = k1 • (q • P) := by
  rw [hQ, add_smul, mul_smul]
  abel
