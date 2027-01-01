import Mathlib

namespace ECDLP.R1021

/-- Hypotheses for the `G_6`-quotient randomized-restart collision-budget
conservation statement `ECDLP.R1021.H2`.

* `3 < r` (prime group order `r > 3`, so `r - 1 > 0`);
* `1 ≤ R` (number of independent restarts);
* `1 ≤ W` (steps per restart);
* `1 ≤ c` (constant factor in the collision budget);
* `6 * c * R * W^2 ≥ r - 1` is the achieved aggregate collision budget. -/
def G6RestartCollisionHyp (r : ℕ) (R W c : ℝ) : Prop :=
  3 < r ∧
  1 ≤ R ∧
  1 ≤ W ∧
  1 ≤ c ∧
  6 * c * R * W ^ 2 ≥ (r : ℝ) - 1

/-- Aggregate collision budget for `R` restarts of `W` steps each. -/
noncomputable def aggregateCollisionBudget (R W c : ℝ) : ℝ :=
  6 * c * R * W ^ 2

/-- Total work over `R` restarts of `W` steps each: `W_tot = R W`. -/
noncomputable def totalRestartWork (R W : ℝ) : ℝ :=
  R * W

/-- Total-work collision budget `6 c W_tot^2`. -/
noncomputable def totalWorkBudget (c Wtot : ℝ) : ℝ :=
  6 * c * Wtot ^ 2

/-- The calibrated `sqrt(6)` order-6 Pollard-rho baseline in terms of the
order-6 orbit count `N_6 = (r - 1) / 6`, written uniformly in `r > 3`:
`6 c W_tot^2 ≥ R (r - 1)` implies the collision budget against `r - 1`
scales with `R`. -/
theorem aggregate_budget_scaling (r : ℕ) (R W c : ℝ)
    (hR : 1 ≤ R) (hbudget : 6 * c * R * W ^ 2 ≥ (r : ℝ) - 1) :
    6 * c * (R * W) ^ 2 ≥ R * ((r : ℝ) - 1) := by
  have hRnonneg : 0 ≤ R := by linarith
  have hmul := mul_le_mul_of_nonneg_left hbudget hRnonneg
  have hleft : R * (6 * c * R * W ^ 2) = 6 * c * (R * W) ^ 2 := by ring
  calc
    6 * c * (R * W) ^ 2 = R * (6 * c * R * W ^ 2) := hleft.symm
    _ ≥ R * ((r : ℝ) - 1) := hmul

/-- `ECDLP.R1021.H2_proof`: randomized `G_6`-quotient restarts incur a
`√R` work penalty.  If `R ≥ 1`, `W ≥ 1`, `c ≥ 1`, `r > 3`, and the aggregate
collision budget `6 c R W^2 ≥ r - 1` is achieved, then with total work
`W_tot = R W` we have both
`6 c W_tot^2 ≥ R (r - 1)` and `6 c W_tot^2 ≥ r - 1`. -/
theorem H2_proof (r : ℕ) (R W c : ℝ)
    (h : G6RestartCollisionHyp r R W c) :
    6 * c * (R * W) ^ 2 ≥ R * ((r : ℝ) - 1) ∧
    6 * c * (R * W) ^ 2 ≥ (r : ℝ) - 1 := by
  rcases h with ⟨hr, hR, hW, hc, hbudget⟩
  have hscaled : 6 * c * (R * W) ^ 2 ≥ R * ((r : ℝ) - 1) :=
    aggregate_budget_scaling r R W c hR hbudget
  have hrR : (3 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrm1 : 0 ≤ (r : ℝ) - 1 := by linarith
  have hRmul : R * ((r : ℝ) - 1) ≥ (r : ℝ) - 1 := by
    have hdiff : R * ((r : ℝ) - 1) - ((r : ℝ) - 1) =
        (R - 1) * ((r : ℝ) - 1) := by ring
    nlinarith
  exact ⟨hscaled, le_trans hRmul hscaled⟩

/-- Consolidated relational form: with `W_tot = R W`, the aggregate budget
transfers to `6 c W_tot^2 ≥ R (r - 1) ≥ r - 1`. -/
theorem H2 (r : ℕ) (R W c : ℝ)
    (h : G6RestartCollisionHyp r R W c) :
    6 * c * (totalRestartWork R W) ^ 2 ≥ R * ((r : ℝ) - 1) ∧
    6 * c * (totalRestartWork R W) ^ 2 ≥ (r : ℝ) - 1 ∧
    R * ((r : ℝ) - 1) ≥ (r : ℝ) - 1 := by
  rcases h with ⟨hr, hR, hW, hc, hbudget⟩
  have hproof := H2_proof r R W c ⟨hr, hR, hW, hc, hbudget⟩
  have hmono : R * ((r : ℝ) - 1) ≥ (r : ℝ) - 1 := by
    have hrR : (3 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hrm1 : 0 ≤ (r : ℝ) - 1 := by linarith
    nlinarith
  refine ⟨?_, hproof.2, hmono⟩
  simpa [totalRestartWork] using hproof.1

end ECDLP.R1021
