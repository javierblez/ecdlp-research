import Mathlib

namespace R107_1_ParsevalGap

/-- Exact Parseval pigeonhole lower bound for the second-largest squared eigenvalue modulus:
if `r - 1` nontrivial Fourier modes `f : Fin (r - 1) → ℚ` satisfy the Parseval identity
`∑ i, f i = (r : ℚ) / m - 1` and `∀ i, f i ≤ lam2_sq`, then
`(r - m) ≤ m * (r - 1) * lam2_sq`. -/
theorem parseval_second_eigenvalue_lower_bound
    (r m : ℕ) (hr : 1 < r) (hm : 0 < m)
    (f : Fin (r - 1) → ℚ) (lam2_sq : ℚ)
    (hparseval : ∑ i : Fin (r - 1), f i = (r : ℚ) / (m : ℚ) - 1)
    (hmax : ∀ i : Fin (r - 1), f i ≤ lam2_sq) :
    (r : ℚ) - (m : ℚ) ≤ (m : ℚ) * ((r : ℚ) - 1) * lam2_sq := by
  have hsum_le : ∑ i : Fin (r - 1), f i ≤ ∑ _i : Fin (r - 1), lam2_sq :=
    Finset.sum_le_sum (fun i _ => hmax i)
  rw [hparseval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
  have hcast : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
    rw [Nat.cast_sub (le_of_lt hr), Nat.cast_one]
  rw [hcast] at hsum_le
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hm_ne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
  have hmul := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hm_pos)
  have hlhs : (m : ℚ) * ((r : ℚ) / (m : ℚ) - 1) = (r : ℚ) - (m : ℚ) := by
    field_simp [hm_ne]
  rw [hlhs] at hmul
  linarith

/-- Discrete Cauchy-Schwarz L1-to-L2 inequality on `Fin n`, used to bound
`4 * ||μ^{*t} - U||_TV^2 ≤ r * ||μ^{*t} - U||_2^2`. -/
theorem l1_sq_le_card_mul_l2_sq (n : ℕ) (v : Fin n → ℚ) :
    (∑ i : Fin n, |v i|) ^ 2 ≤ (n : ℚ) * ∑ i : Fin n, (v i) ^ 2 := by
  have h0 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (|v i| - |v j|) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ i : Fin n, ∑ j : Fin n, (|v i| - |v j|) ^ 2 =
      2 * (n : ℚ) * (∑ i : Fin n, (v i) ^ 2) - 2 * (∑ i : Fin n, |v i|) ^ 2 := by
    have h1 : ∀ i j : Fin n, (|v i| - |v j|) ^ 2 = (v i) ^ 2 + (v j) ^ 2 - 2 * (|v i| * |v j|) := by
      intro i j
      have hi : |v i| ^ 2 = (v i) ^ 2 := sq_abs (v i)
      have hj : |v j| ^ 2 = (v j) ^ 2 := sq_abs (v j)
      nlinarith
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- Monotone contraction of spectral powers `lam2^(t+1) ≤ lam2^t` for `0 ≤ lam2 ≤ 1`. -/
theorem spectral_power_decay (lam2 : ℚ) (h0 : 0 ≤ lam2) (h1 : lam2 ≤ 1) (t : ℕ) :
    lam2 ^ (t + 1) ≤ lam2 ^ t := by
  rw [pow_succ]
  have hp : 0 ≤ lam2 ^ t := pow_nonneg h0 t
  nlinarith

end R107_1_ParsevalGap
