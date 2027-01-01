import Mathlib

namespace ECDLP.R1020

/-- Total work over `R` restarts of a single run of work `W_run`. -/
noncomputable def totalRestartWork (R Wrun : ℝ) : ℝ :=
  R * Wrun

/-- Total field work in a `G_6`-quotient walk with `C_lat` field
multiplications per step and total restart work `W_tot`. -/
noncomputable def totalFieldWork (Clat Wtot : ℝ) : ℝ :=
  Clat * Wtot

/-- Explicit hypotheses for `ECDLP.R1020.H3`:

* `r ≥ 7` is the prime group order of a `j = 0` curve;
* `R ≥ 1` is the number of independent restarts;
* `C_lat ≥ 1` is the field-multiplication cost per Lattès walk step;
* `W_tot = R * W_run` and `W_field = C_lat * W_tot`;
* `4 * W_run^2 ≥ r - 1` is the expected birthday-collision bound per run.
-/
def G6LattesWalkWorkHyp (r : ℕ) (R Clat Wrun Wtot Wfield : ℝ) : Prop :=
  7 ≤ r ∧
  1 ≤ R ∧
  1 ≤ Clat ∧
  Wtot = R * Wrun ∧
  Wfield = Clat * Wtot ∧
  4 * Wrun ^ 2 ≥ (r : ℝ) - 1

/-- From the calibrated birthday-collision bound
`6 * W_run^2 ≥ (pi / 2) * (r - 1)` and `pi > 3`, derive the integer
convenient bound `4 * W_run^2 ≥ r - 1`. -/
theorem birthday_bound_from_pi {r : ℕ} {Wrun : ℝ}
    (hpi_cal : 6 * Wrun ^ 2 ≥ (Real.pi / 2) * ((r : ℝ) - 1))
    (hr : 7 ≤ r) :
    4 * Wrun ^ 2 ≥ (r : ℝ) - 1 := by
  have hx : 0 ≤ (r : ℝ) - 1 := by
    have : (7 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hmid : (Real.pi / 2) * ((r : ℝ) - 1) ≥ (3 / 2) * ((r : ℝ) - 1) := by
    nlinarith
  have h6 : 6 * Wrun ^ 2 ≥ (3 / 2) * ((r : ℝ) - 1) := le_trans hmid hpi_cal
  nlinarith

/-- `ECDLP.R1020.H3`: `G_6`-quotient Lattès-walk restart and field-work
conservation.  From the per-run birthday bound `4 W_run^2 ≥ r - 1`, `R ≥ 1`
restarts, and `C_lat ≥ 1` field multiplications per step, both the total
restart work and total field work satisfy the barrier inequalities. -/
theorem H3 (r : ℕ) (R Clat Wrun Wtot Wfield : ℝ)
    (h : G6LattesWalkWorkHyp r R Clat Wrun Wtot Wfield) :
    4 * Wtot ^ 2 ≥ (r : ℝ) - 1 ∧
    4 * Wfield ^ 2 ≥ Clat ^ 2 * ((r : ℝ) - 1) ∧
    4 * Wfield ^ 2 ≥ (r : ℝ) - 1 := by
  rcases h with ⟨hr, hR, hC, hWtot, hWfield, hbirth⟩
  have hx : 0 ≤ (r : ℝ) - 1 := by
    have : (7 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hR2 : 1 ≤ R ^ 2 := by nlinarith [sq_nonneg (R - 1)]
  have hWsq : Wrun ^ 2 ≤ Wtot ^ 2 := by
    rw [hWtot]
    have hdiff : (R * Wrun) ^ 2 - Wrun ^ 2 = (R ^ 2 - 1) * Wrun ^ 2 := by ring
    nlinarith [sq_nonneg Wrun, hdiff, hR2]
  have hw1 : 4 * Wtot ^ 2 ≥ (r : ℝ) - 1 := by nlinarith
  have hC2 : 1 ≤ Clat ^ 2 := by nlinarith [sq_nonneg (Clat - 1)]
  have hwf_ge : 4 * Wfield ^ 2 ≥ Clat ^ 2 * ((r : ℝ) - 1) := by
    rw [hWfield]
    have hfactor : 4 * (Clat * Wtot) ^ 2 = Clat ^ 2 * (4 * Wtot ^ 2) := by ring
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left hw1 (sq_nonneg Clat)
  have hwf_ge2 : 4 * Wfield ^ 2 ≥ (r : ℝ) - 1 := by
    calc (r : ℝ) - 1 = 1 * ((r : ℝ) - 1) := by ring
      _ ≤ Clat ^ 2 * ((r : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right hC2 hx
      _ ≤ 4 * Wfield ^ 2 := hwf_ge
  exact ⟨hw1, hwf_ge, hwf_ge2⟩

/-- `ECDLP.R1020.main`: the consolidated `G_6`-quotient barrier package,
stating both the restart work floor and the field-work floor for the
Lattès-walk model. -/
theorem main (r : ℕ) (R Clat Wrun Wtot Wfield : ℝ)
    (h : G6LattesWalkWorkHyp r R Clat Wrun Wtot Wfield) :
    4 * Wtot ^ 2 ≥ (r : ℝ) - 1 ∧
    4 * Wfield ^ 2 ≥ Clat ^ 2 * ((r : ℝ) - 1) ∧
    4 * Wfield ^ 2 ≥ (r : ℝ) - 1 :=
  H3 r R Clat Wrun Wtot Wfield h

/-- Alias for the `G_6`-quotient Lattès-walk barrier conclusion. -/
theorem barrier (r : ℕ) (R Clat Wrun Wtot Wfield : ℝ)
    (h : G6LattesWalkWorkHyp r R Clat Wrun Wtot Wfield) :
    4 * Wfield ^ 2 ≥ (r : ℝ) - 1 :=
  (main r R Clat Wrun Wtot Wfield h).2.2

end ECDLP.R1020
