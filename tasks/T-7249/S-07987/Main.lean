import Mathlib

theorem cofactor_projection {G : Type*} [AddCommGroup G] (P Q : G) (k c : ℤ)
    (h : Q = k • P) : c • Q = k • (c • P) := by
  subst h
  exact smul_comm c k P

theorem cofactor_projection_nat {G : Type*} [AddCommGroup G] (P Q : G) (k : ℤ) (c : ℕ)
    (h : Q = k • P) : c • Q = k • (c • P) := by
  subst h
  exact smul_comm c k P
