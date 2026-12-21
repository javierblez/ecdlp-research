import Mathlib

theorem isogenyWalkDegree_mul (ell a b : ℕ) :
    ell ^ a * ell ^ b = ell ^ (a + b) := by
  exact (pow_add ell a b).symm

theorem isogenyWalkDegree_mono (ell a b : ℕ)
    (h_one : 1 ≤ ell) (h_ab : a ≤ b) :
    ell ^ a ≤ ell ^ b := by
  exact pow_le_pow_right₀ h_one h_ab
