import Mathlib.Tactic.Linarith

/-!
# R122.1: Semaev f_m Resultant Variable-Degree Doubling
The Semaev summation polynomial recursion `f_m = Res_X(f_{m-1}, f_3)` doubles the degree
in each variable at every step: `deg_{x_i}(f_3) = 2`, `deg_{x_i}(f_4) = 4`, and in general
`deg_{x_i}(f_{m+1}) = 2 * deg_{x_i}(f_m) = 2^(m - 1)`.
-/

def semaevDeg : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 1 => 2 * semaevDeg n

theorem semaev_fm_var_degree (m : ℕ) (hm : 2 ≤ m) :
    semaevDeg m = 2 ^ (m - 2) := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk; rfl
    · have hk2 : 2 ≤ k := by omega
      have hih := ih hk2
      have hstep : semaevDeg (k + 1) = 2 * semaevDeg k := by
        cases k with
        | zero => omega
        | succ j =>
          cases j with
          | zero => omega
          | succ i => rfl
      rw [hstep, hih]
      have hexp : k + 1 - 2 = (k - 2) + 1 := by omega
      rw [hexp, pow_succ, mul_comm]
