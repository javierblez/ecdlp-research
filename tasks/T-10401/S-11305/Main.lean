import Mathlib

/-!
# ECDLP.R1007.H3 — Prime-field GHS Weil-descent barrier (arithmetic core)

For all natural numbers n, p, r with n >= 2, p >= 5, and r <= 2*p, we prove
  2*n - 2 >= n   and   p^2 > r.

These are the two elementary inequalities required by the GHS Weil-descent
barrier analysis: for n >= 2 the genus exponent satisfies 2 - 2/n >= 1,
and every prime-field group order r <= 2p is dominated by p^2 (indeed p > sqrt(r)).
-/

theorem ECDLP_R1007_H3 (n p r : ℕ) (hn : 2 ≤ n) (hp : 5 ≤ p) (hr : r ≤ 2 * p) :
    2 * n - 2 ≥ n ∧ p ^ 2 > r := by
  constructor
  · omega
  · have hp_pos : 0 < p := by omega
    have h5p : 5 * p ≤ p * p := Nat.mul_le_mul_right p hp
    have h2p : 2 * p < 5 * p := Nat.mul_lt_mul_of_pos_right (by norm_num) hp_pos
    have hpp : 2 * p < p * p := lt_of_lt_of_le h2p h5p
    have hpr : r < p ^ 2 := by
      rw [pow_two]
      exact lt_of_le_of_lt hr hpp
    exact hpr
