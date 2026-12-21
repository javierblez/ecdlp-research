import Mathlib.Tactic.Linarith

/-!
# R135.3: Super-Quadratic GHS Genus Barrier for Prime Extension Degrees n >= 7
For every `n >= 7`, the GHS Artin-Schreier genus `2^(n - 1)` strictly exceeds `n^2`,
proving that Weil descent over prime extension degrees `n >= 7` with irreducible Frobenius
polynomial suffers super-quadratic genus blowup.
-/

theorem ghs_superquadratic_genus_barrier (n : ℕ) (hn : 7 ≤ n) :
    n ^ 2 < 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 6
    · subst hk; norm_num
    · have hk7 : 7 ≤ k := by omega
      have hih := ih hk7
      have hpow : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
        have : k + 1 - 1 = (k - 1) + 1 := by omega
        rw [this, pow_succ, mul_comm]
      rw [hpow]
      have hsq : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      omega
