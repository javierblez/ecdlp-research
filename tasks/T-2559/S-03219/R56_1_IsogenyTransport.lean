import Mathlib

namespace R56_1_IsogenyTransport

/-- Forward ECDLP transport along any group homomorphism `psi : G1 →+ G2`:
if `n • P = Q`, then `n • psi P = psi Q`. -/
theorem isogeny_forward {G1 G2 : Type*} [AddCommGroup G1] [AddCommGroup G2]
    (psi : G1 →+ G2) (P Q : G1) (n : ℤ) (h : n • P = Q) :
    n • psi P = psi Q := by
  rw [← map_zsmul, h]

/-- Backward ECDLP transport via dual 3-isogeny `psi_hat : G2 →+ G1` satisfying
`psi_hat (psi X) = 3 • X`: if `n • psi P = psi Q`, then `(3 * n) • P = 3 • Q`. -/
theorem isogeny_dual_pullback {G1 G2 : Type*} [AddCommGroup G1] [AddCommGroup G2]
    (psi : G1 →+ G2) (psi_hat : G2 →+ G1)
    (hdual : ∀ X : G1, psi_hat (psi X) = (3 : ℤ) • X)
    (P Q : G1) (n : ℤ) (h : n • psi P = psi Q) :
    (3 * n) • P = (3 : ℤ) • Q := by
  have h1 : psi_hat (n • psi P) = psi_hat (psi Q) := congrArg psi_hat h
  rw [map_zsmul, hdual P, hdual Q] at h1
  rw [mul_comm, mul_zsmul]
  exact h1

/-- Exact uniqueness mod `r` when `gcd(3, r) = 1` (`3 * inv3 = 1` in `ZMod r`):
if `3 * n1 = 3 * n2` in `ZMod r`, then `n1 = n2`. -/
theorem isogeny_scalar_cancel_3 {r : ℕ} (n1 n2 inv3 : ZMod r)
    (hinv : (3 : ZMod r) * inv3 = 1) (h : (3 : ZMod r) * n1 = (3 : ZMod r) * n2) :
    n1 = n2 := by
  calc
    n1 = 1 * n1 := (one_mul n1).symm
    _ = ((3 : ZMod r) * inv3) * n1 := by rw [hinv]
    _ = inv3 * ((3 : ZMod r) * n1) := by ring
    _ = inv3 * ((3 : ZMod r) * n2) := by rw [h]
    _ = ((3 : ZMod r) * inv3) * n2 := by ring
    _ = 1 * n2 := by rw [hinv]
    _ = n2 := one_mul n2

/-- Finite-`r` G_6-reduced query lower bound under 3-isogeny transport:
if `(6 * C(t+2, 2) + 1) / r ≥ 1/2`, then `r ≤ 12 * C(t+2, 2) + 2`. -/
theorem g6_isogeny_half_prob_bound (r t : ℕ) (hr : 3 < r)
    (hp : (1 : ℚ) / 2 ≤ ((6 * Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) / (r : ℚ)) :
    r ≤ 12 * Nat.choose (t + 2) 2 + 2 := by
  have hrq : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (by omega)
  have h1 : (r : ℚ) ≤ 2 * ((6 * Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) := by
    have hmul := (div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hrq).mp hp
    linarith
  have h2 : (r : ℚ) ≤ ((12 * Nat.choose (t + 2) 2 + 2 : ℕ) : ℚ) := by
    push_cast at h1 ⊢
    linarith
  exact Nat.cast_le.mp h2

end R56_1_IsogenyTransport
