import Mathlib.Tactic.Linarith

/-!
# R140.2: Shoup GGM Half-Probability Omega(sqrt(r)) Query Lower Bound
If `q` generic group oracle queries achieve union-bound collision probability >= 1/2
(`r <= q * (q - 1)` for `r >= 1`), then `r < q^2`, proving `q > sqrt(r)`.
-/

theorem ggm_half_prob_sqrt_barrier (q r : ℕ) (hr : 1 ≤ r) (hprob : r ≤ q * (q - 1)) :
    r < q ^ 2 := by
  cases q with
  | zero => simp at hprob; omega
  | succ k =>
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub] at hprob
    nlinarith
