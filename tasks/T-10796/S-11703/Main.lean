import Mathlib

namespace ECDLP.R1021

/-- Hypotheses for `ECDLP.R1021.H3` `{2,3}`-double-base field-work
conservation.

* `3 < r` (prime group order `r > 3`);
* `1 ≤ c` (base constant `c ≥ 1`);
* `1 ≤ Cdbc` (`C_DBC ≥ 1` field multiplications per double-base group step);
* `0 ≤ Wdbc` (nonnegative double-base step work);
* `Wfield ≥ Cdbc * Wdbc` (field-work lower bound);
* `6 * c * Wdbc^2 ≥ r - 1` (collision budget in group steps). -/
def DoubleBaseFieldWorkHyp (r : ℕ) (c Cdbc Wdbc Wfield : ℝ) : Prop :=
  3 < r ∧
  1 ≤ c ∧
  1 ≤ Cdbc ∧
  0 ≤ Wdbc ∧
  Cdbc * Wdbc ≤ Wfield ∧
  6 * c * Wdbc ^ 2 ≥ (r : ℝ) - 1

/-- Total field work from `C_DBC` field multiplications per group step. -/
noncomputable def fieldWork (Cdbc Wdbc : ℝ) : ℝ :=
  Cdbc * Wdbc

/-- `ECDLP.R1021.H3_proof`: `{2,3}`-double-base field-work conservation.
If each group step costs at least `C_DBC ≥ 1` field multiplications and
`6 c W_DBC^2 ≥ r - 1`, then
`6 c W_field^2 ≥ C_DBC^2 (r - 1) ≥ r - 1`. -/
theorem H3_proof (r : ℕ) (c Cdbc Wdbc Wfield : ℝ)
    (h : DoubleBaseFieldWorkHyp r c Cdbc Wdbc Wfield) :
    6 * c * Wfield ^ 2 ≥ Cdbc ^ 2 * ((r : ℝ) - 1) ∧
    6 * c * Wfield ^ 2 ≥ (r : ℝ) - 1 := by
  rcases h with ⟨hr, hc, hC, hWdbc, hfield, hbudget⟩
  have hCnonneg : 0 ≤ Cdbc := by linarith
  have hCWnonneg : 0 ≤ Cdbc * Wdbc := mul_nonneg hCnonneg hWdbc
  have hfield_nonneg : 0 ≤ Wfield := le_trans hCWnonneg hfield
  have hsq : (Cdbc * Wdbc) ^ 2 ≤ Wfield ^ 2 := by
    have hdiff : Wfield ^ 2 - (Cdbc * Wdbc) ^ 2 =
        (Wfield - Cdbc * Wdbc) * (Wfield + Cdbc * Wdbc) := by ring
    have h1 : 0 ≤ Wfield - Cdbc * Wdbc := by linarith
    have h2 : 0 ≤ Wfield + Cdbc * Wdbc := by linarith
    have hprod : 0 ≤ (Wfield - Cdbc * Wdbc) * (Wfield + Cdbc * Wdbc) :=
      mul_nonneg h1 h2
    linarith
  have h6c_nonneg : 0 ≤ 6 * c := by nlinarith
  have h6cW : 6 * c * Wfield ^ 2 ≥ 6 * c * (Cdbc * Wdbc) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq h6c_nonneg
  have h6cW_eq : 6 * c * (Cdbc * Wdbc) ^ 2 =
      Cdbc ^ 2 * (6 * c * Wdbc ^ 2) := by ring
  have hbudget_scaled : Cdbc ^ 2 * (6 * c * Wdbc ^ 2) ≥
      Cdbc ^ 2 * ((r : ℝ) - 1) :=
    mul_le_mul_of_nonneg_left hbudget (sq_nonneg Cdbc)
  have hfirst : 6 * c * Wfield ^ 2 ≥ Cdbc ^ 2 * ((r : ℝ) - 1) := by
    rw [h6cW_eq] at h6cW
    exact le_trans hbudget_scaled h6cW
  have hC2 : 1 ≤ Cdbc ^ 2 := by nlinarith [sq_nonneg (Cdbc - 1)]
  have hrR : (3 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrm1 : 0 ≤ (r : ℝ) - 1 := by linarith
  have hsecond : 6 * c * Wfield ^ 2 ≥ (r : ℝ) - 1 := by
    calc (r : ℝ) - 1 = 1 * ((r : ℝ) - 1) := by ring
      _ ≤ Cdbc ^ 2 * ((r : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right hC2 hrm1
      _ ≤ 6 * c * Wfield ^ 2 := hfirst
  exact ⟨hfirst, hsecond⟩

/-- Consolidated `ECDLP.R1021.main` double-base field-work barrier. -/
theorem main (r : ℕ) (c Cdbc Wdbc Wfield : ℝ)
    (h : DoubleBaseFieldWorkHyp r c Cdbc Wdbc Wfield) :
    6 * c * Wfield ^ 2 ≥ Cdbc ^ 2 * ((r : ℝ) - 1) ∧
    6 * c * Wfield ^ 2 ≥ (r : ℝ) - 1 :=
  H3_proof r c Cdbc Wdbc Wfield h

/-- Final verified R1021 double-base barrier package:
mentions the explicit field-work definition `C_DBC * W_DBC` and restates the
two field-work inequalities. -/
theorem R1021_verified (r : ℕ) (c Cdbc Wdbc Wfield : ℝ)
    (h : DoubleBaseFieldWorkHyp r c Cdbc Wdbc Wfield) :
    (fieldWork Cdbc Wdbc ≤ Wfield ∧
      Cdbc ^ 2 * ((r : ℝ) - 1) ≥ (r : ℝ) - 1) ∧
    6 * c * Wfield ^ 2 ≥ Cdbc ^ 2 * ((r : ℝ) - 1) ∧
    6 * c * Wfield ^ 2 ≥ (r : ℝ) - 1 := by
  have hmain := main r c Cdbc Wdbc Wfield h
  rcases h with ⟨hr, hc, hC, hWdbc, hfield, hbudget⟩
  have hC2 : 1 ≤ Cdbc ^ 2 := by nlinarith [sq_nonneg (Cdbc - 1)]
  have hrR : (3 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrm1 : 0 ≤ (r : ℝ) - 1 := by linarith
  have hC2m1 : Cdbc ^ 2 * ((r : ℝ) - 1) ≥ (r : ℝ) - 1 := by
    calc (r : ℝ) - 1 = 1 * ((r : ℝ) - 1) := by ring
      _ ≤ Cdbc ^ 2 * ((r : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right hC2 hrm1
  exact ⟨⟨by simpa [fieldWork] using hfield, hC2m1⟩, hmain⟩

end ECDLP.R1021
