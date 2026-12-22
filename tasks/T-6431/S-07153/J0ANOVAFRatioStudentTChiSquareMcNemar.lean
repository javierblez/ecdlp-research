import Mathlib.Tactic

/-!
# ANOVA, F-Ratio, Student t, Pearson Chi-Square, and McNemar Test

Five classical hypothesis-testing and variance-decomposition theorems:
1. ANOVA sum-of-squares decomposition SST = SSW + SSB under orthogonality.
2. F-ratio MSB / MSW nonnegativity and unit threshold MSB / MSW = 1 iff MSB = MSW.
3. Student t statistic antisymmetry t(-d) = -t(d) and squared relation t^2 = d^2 / se^2.
4. Pearson chi-square goodness-of-fit nonnegativity and zero iff observed equals expected.
5. McNemar paired statistic symmetry, nonnegativity, zero iff b = c, and Edwards correction bound.
-/

namespace J0ANOVAFRatioStudentTChiSquareMcNemar

/-- ANOVA orthogonal decomposition: sum (y - ybar)^2 = sum (y - g)^2 + sum (g - ybar)^2. -/
theorem anova_ss_decomposition {ι K : Type*} [CommRing K] (s : Finset ι)
    (y g : ι → K) (ybar : K)
    (horth : ∑ i ∈ s, (y i - g i) * (g i - ybar) = 0) :
    ∑ i ∈ s, (y i - ybar) ^ 2 =
      ∑ i ∈ s, (y i - g i) ^ 2 + ∑ i ∈ s, (g i - ybar) ^ 2 := by
  have hterm : ∀ i, (y i - ybar) ^ 2 =
      (y i - g i) ^ 2 + 2 * ((y i - g i) * (g i - ybar)) + (g i - ybar) ^ 2 := by
    intro i; ring
  calc ∑ i ∈ s, (y i - ybar) ^ 2
      = ∑ i ∈ s, ((y i - g i) ^ 2 + 2 * ((y i - g i) * (g i - ybar)) + (g i - ybar) ^ 2) := by
          simp_rw [hterm]
    _ = ∑ i ∈ s, (y i - g i) ^ 2 +
          2 * ∑ i ∈ s, (y i - g i) * (g i - ybar) +
          ∑ i ∈ s, (g i - ybar) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ = ∑ i ∈ s, (y i - g i) ^ 2 + ∑ i ∈ s, (g i - ybar) ^ 2 := by
          rw [horth, mul_zero, add_zero]

/-- F-ratio MSB / MSW is nonnegative, equals 1 iff MSB = MSW, and exceeds 1 iff MSB > MSW. -/
theorem f_ratio_properties {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (msb msw : K) (hb : 0 ≤ msb) (hw : 0 < msw) :
    0 ≤ msb / msw ∧ (msb / msw = 1 ↔ msb = msw) ∧ (1 < msb / msw ↔ msw < msb) := by
  exact ⟨div_nonneg hb hw.le, div_eq_one_iff_eq hw.ne', one_lt_div hw⟩

/-- Student t statistic d / se is odd in d and squares to d^2 / se^2. -/
theorem student_t_symmetry_square {K : Type*} [Field K] (d se : K) (hse : se ≠ 0) :
    (-d) / se = -(d / se) ∧ (d / se) ^ 2 = d ^ 2 / se ^ 2 := by
  exact ⟨neg_div se d, div_pow d se 2⟩

/-- Pearson chi-square sum (obs - exp)^2 / exp is nonnegative and vanishes iff obs = exp pointwise. -/
theorem chi_square_nonneg_zero_iff {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (obs exp : ι → K) (hexp : ∀ i ∈ s, 0 < exp i) :
    0 ≤ ∑ i ∈ s, (obs i - exp i) ^ 2 / exp i ∧
      (∑ i ∈ s, (obs i - exp i) ^ 2 / exp i = 0 ↔ ∀ i ∈ s, obs i = exp i) := by
  have hnn : ∀ i ∈ s, 0 ≤ (obs i - exp i) ^ 2 / exp i := fun i hi =>
    div_nonneg (sq_nonneg _) (hexp i hi).le
  refine ⟨Finset.sum_nonneg hnn, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro h i hi
    have hz := h i hi
    have hne : exp i ≠ 0 := (hexp i hi).ne'
    have hsq : (obs i - exp i) ^ 2 = 0 := (div_eq_zero_iff.mp hz).resolve_right hne
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h i hi
    simp [h i hi]

/-- McNemar statistic (b - c)^2 / (b + c) is symmetric, vanishes iff b = c, and dominates Edwards. -/
theorem mcnemar_symmetry_edwards {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (b c : K) (hsum : 0 < b + c) :
    (b - c) ^ 2 / (b + c) = (c - b) ^ 2 / (b + c) ∧
      ((b - c) ^ 2 / (b + c) = 0 ↔ b = c) ∧
      (1 ≤ |b - c| → (|b - c| - 1) ^ 2 / (b + c) ≤ (b - c) ^ 2 / (b + c)) := by
  refine ⟨by congr 1; ring, ?_, ?_⟩
  · constructor
    · intro h
      have hsq : (b - c) ^ 2 = 0 := (div_eq_zero_iff.mp h).resolve_right hsum.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · intro h; simp [h]
  · intro habs
    have hnum : (|b - c| - 1) ^ 2 ≤ (b - c) ^ 2 := by
      have : (b - c) ^ 2 = |b - c| ^ 2 := (sq_abs (b - c)).symm
      rw [this]; nlinarith
    exact div_le_div_of_nonneg_right hnum hsum.le

end J0ANOVAFRatioStudentTChiSquareMcNemar
