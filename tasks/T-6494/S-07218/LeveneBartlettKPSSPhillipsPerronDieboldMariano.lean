import Mathlib.Tactic

/-!
# Levene, Bartlett, KPSS, Phillips-Perron, and Diebold-Mariano Tests

Five variance-equality, stationarity, and forecast-comparison theorems:
1. Levene absolute deviation nonnegativity, shift invariance, and zero iff equal.
2. Bartlett pooled variance lies between min and max group variances.
3. KPSS partial-sum recurrence and zero initial value.
4. Phillips-Perron positive scaling preserves statistic sign.
5. Diebold-Mariano loss differential antisymmetry and transitivity.
-/

namespace LeveneBartlettKPSSPhillipsPerronDieboldMariano

theorem levene_dev_props {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (y c s : K) :
    0 ≤ |y - c| ∧ |(y + s) - (c + s)| = |y - c| ∧ (|y - c| = 0 ↔ y = c) :=
  ⟨abs_nonneg _, by congr 1; ring, by rw [abs_eq_zero, sub_eq_zero]⟩

theorem bartlett_pooled_bounds {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (n1 n2 v1 v2 : K) (h1 : 0 < n1) (h2 : 0 < n2) :
    let sp := (n1 * v1 + n2 * v2) / (n1 + n2)
    min v1 v2 ≤ sp ∧ sp ≤ max v1 v2 := by
  dsimp only
  have hden : 0 < n1 + n2 := by linarith
  exact ⟨(le_div_iff₀ hden).mpr (by nlinarith [min_le_left v1 v2, min_le_right v1 v2]),
    (div_le_iff₀ hden).mpr (by nlinarith [le_max_left v1 v2, le_max_right v1 v2])⟩

theorem kpss_partial_sum {K : Type*} [CommRing K] (e : ℕ → K) (n : ℕ) :
    let S (k : ℕ) := ∑ i ∈ Finset.range k, e i
    S 0 = 0 ∧ S (n + 1) = S n + e n ∧ S (n + 1) - S n = e n := by
  dsimp only
  exact ⟨Finset.sum_range_zero e, Finset.sum_range_succ e n,
    by rw [Finset.sum_range_succ]; ring⟩

theorem phillips_perron_sign {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (t s : K) (hs : 0 < s) :
    (t / s < 0 ↔ t < 0) ∧ (t / s = 0 ↔ t = 0) ∧ (0 < t / s ↔ 0 < t) :=
  ⟨⟨fun h => by nlinarith [div_mul_cancel₀ t hs.ne'], fun h => div_neg_of_neg_of_pos h hs⟩,
    div_eq_zero_iff.trans (by simp [hs.ne']),
    ⟨fun h => by nlinarith [div_mul_cancel₀ t hs.ne'], fun h => div_pos h hs⟩⟩

theorem diebold_mariano_props {K : Type*} [CommRing K] (L1 L2 L3 : K) :
    (L1 - L2) = -(L2 - L1) ∧ (L1 - L2) + (L2 - L3) = L1 - L3 ∧ (L1 - L2 = 0 ↔ L1 = L2) :=
  ⟨by ring, by ring, sub_eq_zero⟩

end LeveneBartlettKPSSPhillipsPerronDieboldMariano
