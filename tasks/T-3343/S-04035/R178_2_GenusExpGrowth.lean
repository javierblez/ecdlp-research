import Mathlib.Tactic.Linarith

/-!
# R178.2: Exponential GHS Genus Lower Bound `n + 1 ≤ 2 ^ n`
Proves by induction on `n : ℕ` that `n + 1 ≤ 2 ^ n`, capturing the exponential
blowup of the GHS Artin-Schreier / Kummer cover genus relative to extension degree `n`.
-/

theorem ghs_genus_exp_lower (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [pow_succ, Nat.mul_two]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
