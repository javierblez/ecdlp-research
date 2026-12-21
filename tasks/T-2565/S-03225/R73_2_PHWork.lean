import Mathlib

namespace R73_2_PHWork

/-- Subgroup dominance of Pohlig-Hellman work: if `W_total = W_small + W_max` with
`0 ≤ W_small`, then `W_max ≤ W_total`. -/
theorem ph_work_ge_largest_prime (W_small W_max : ℚ) (hs : 0 ≤ W_small) :
    W_max ≤ W_small + W_max := by
  linarith

/-- Exact prime-power lifting upper bound: `e` digits in subgroup of order `p` cost
`e * c_p`, which is `≤ E_tot * c_max` whenever `e ≤ E_tot` and `0 ≤ c_p ≤ c_max`. -/
theorem ph_prime_power_upper (e E_tot c_p c_max : ℚ)
    (he : 0 ≤ e) (he_le : e ≤ E_tot) (hc : 0 ≤ c_p) (hc_le : c_p ≤ c_max) :
    e * c_p ≤ E_tot * c_max := by
  exact mul_le_mul he_le hc_le hc (le_trans he he_le)

/-- Prime-order immunity: when `N = r` (`h = 1`), Pohlig-Hellman provides zero reduction
over direct generic search (`sqrt(r) / sqrt(N) = 1`, squared `r / N = 1`). -/
theorem ph_prime_order_no_gain (N r : ℚ) (hN : N ≠ 0) (heq : r = N) :
    r / N = 1 := by
  rw [heq, div_self hN]

end R73_2_PHWork
