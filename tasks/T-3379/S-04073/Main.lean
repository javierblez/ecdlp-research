import Mathlib

theorem cyclicKernelTorsion {G : Type*} [AddCommGroup G]
    (K : G) (l m : ℕ) (h : l • K = 0) :
    l • (m • K) = 0 := by
  calc
    l • (m • K) = m • (l • K) := by simp [smul_smul, Nat.mul_comm]
    _ = 0 := by simp [h]
