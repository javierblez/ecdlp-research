import Mathlib

theorem bsgs_collision_recovery {G : Type*} [AddCommGroup G] (P Q : G) (k i j m : ℕ)
    (hQ : Q = k • P) (hk : k = i * m + j) : Q - i • (m • P) = j • P := by
  subst hk
  rw [hQ, add_smul, mul_smul]
  abel
