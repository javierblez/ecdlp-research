import Mathlib.Tactic.Linarith

/-!
# R172.1: Shoup GGM Collision Pair-Count Bound
For `q n : ℕ`, if `2 * q * q ≤ n`, then `2 * (q * (q - 1)) ≤ n`.
-/

theorem shoup_ggm_pair_bound (q n : ℕ) (hq : 2 * q * q ≤ n) :
    2 * (q * (q - 1)) ≤ n := by
  have h1 : q - 1 ≤ q := Nat.sub_le q 1
  have h2 : q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q h1
  have h3 : 2 * (q * (q - 1)) ≤ 2 * (q * q) := Nat.mul_le_mul_left 2 h2
  have h4 : 2 * (q * q) = 2 * q * q := (Nat.mul_assoc 2 q q).symm
  omega
