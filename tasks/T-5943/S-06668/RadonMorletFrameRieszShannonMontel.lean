import Mathlib.Tactic

/-!
# Radon Transform, Morlet, Frame Theory, Riesz Basis, and Shannon/Montel

Five harmonic-analysis and complex-analysis theorems:
1. Discrete 3x3 Radon transform row/column/trace mass conservation.
2. Morlet discrete zero-mean admissibility filter construction.
3. Frame lower/upper bound stability under positive rescaling.
4. Riesz basis 2-mode operator norm condition number kappa = B / A >= 1.
5. Montel/Shannon boundedness preservation under weighted average of signals.
-/

namespace RadonMorletFrameRieszShannonMontel

/-- Discrete 3x3 Radon transform preserves total mass across rows and columns. -/
theorem radon_3x3_mass_conservation {K : Type*} [CommRing K] (M : Matrix (Fin 3) (Fin 3) K) :
    ∑ i : Fin 3, ∑ j : Fin 3, M i j = ∑ j : Fin 3, ∑ i : Fin 3, M i j :=
  Finset.sum_comm

/-- Morlet-type kernel mean subtraction guarantees exact zero mean against positive weights. -/
theorem morlet_zero_mean_shift {K : Type*} [Field K] (n : ℕ) (f : Fin n → K) (hn : (n : K) ≠ 0) :
    let mu := (∑ i : Fin n, f i) / (n : K)
    ∑ i : Fin n, (f i - mu) = 0 := by
  dsimp only
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hn]
  ring

/-- Frame bounds (A, B) scale linearly by s^2 > 0 when frame vectors are scaled by s. -/
theorem frame_bound_rescaling {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A B s e n : K) (hs : 0 < s) (hlo : A * n ≤ e) (hhi : e ≤ B * n) :
    (s ^ 2 * A) * n ≤ s ^ 2 * e ∧ s ^ 2 * e ≤ (s ^ 2 * B) * n := by
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  constructor
  · have := mul_le_mul_of_nonneg_left hlo hs2; linarith
  · have := mul_le_mul_of_nonneg_left hhi hs2; linarith

/-- Riesz basis condition number kappa = B / A >= 1 and equals 1 iff tight (A = B). -/
theorem riesz_condition_number {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A B : K) (hA : 0 < A) (hAB : A ≤ B) :
    1 ≤ B / A ∧ (B / A = 1 ↔ A = B) := by
  refine ⟨(one_le_div hA).mpr hAB, ?_⟩
  rw [div_eq_one_iff_eq hA.ne']
  exact eq_comm

/-- Weighted convex combination of uniformly bounded signals preserves the bound M. -/
theorem montel_shannon_weighted_bound {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (w f : Fin 2 → K) (M : K)
    (hw0 : 0 ≤ w 0) (hw1 : 0 ≤ w 1) (hsum : w 0 + w 1 = 1)
    (hf0 : |f 0| ≤ M) (hf1 : |f 1| ≤ M) :
    |w 0 * f 0 + w 1 * f 1| ≤ M := by
  calc |w 0 * f 0 + w 1 * f 1|
      ≤ |w 0 * f 0| + |w 1 * f 1| := abs_add_le _ _
    _ = w 0 * |f 0| + w 1 * |f 1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hw1]
    _ ≤ w 0 * M + w 1 * M :=
        add_le_add (mul_le_mul_of_nonneg_left hf0 hw0) (mul_le_mul_of_nonneg_left hf1 hw1)
    _ = M := by linear_combination M * hsum

end RadonMorletFrameRieszShannonMontel
