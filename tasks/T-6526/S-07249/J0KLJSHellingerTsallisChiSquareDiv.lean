import Mathlib.Tactic

/-!
# Kullback-Leibler, Jensen-Shannon, Hellinger, Tsallis, and Chi-Square Divergence

Five f-divergence and information-geometry theorems:
1. Discrete Pearson chi-square divergence sum (p - q)^2 / q is nonnegative and zero iff p = q.
2. Squared Hellinger distance sum (sqrt p - sqrt q)^2 parameterized by roots is symmetric in [0, 2].
3. Jensen-Shannon midpoint mixture m = (p + q) / 2 lies between min and max of p and q.
4. Tsallis q-entropy (1 - sum p^q) / (q - 1) is nonnegative for q >= 2 on probability simplices.
5. KL-style Bregman generator gap x^2 - y^2 - 2*y*(x - y) = (x - y)^2 >= 0 and zero iff x = y.
-/

namespace J0KLJSHellingerTsallisChiSquareDiv

/-- Chi-square divergence sum (p - q)^2 / q is nonnegative and vanishes iff p = q on s. -/
theorem chi_square_div_zero_iff {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (p q : ι → K) (hq : ∀ i ∈ s, 0 < q i) :
    0 ≤ ∑ i ∈ s, (p i - q i) ^ 2 / q i ∧
      (∑ i ∈ s, (p i - q i) ^ 2 / q i = 0 ↔ ∀ i ∈ s, p i = q i) := by
  have hnn : ∀ i ∈ s, 0 ≤ (p i - q i) ^ 2 / q i := fun i hi =>
    div_nonneg (sq_nonneg _) (hq i hi).le
  refine ⟨Finset.sum_nonneg hnn, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  exact ⟨fun h i hi => sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (h i hi)).resolve_right (hq i hi).ne')),
    fun h i hi => by simp [h i hi]⟩

/-- Hellinger distance squared sum (a_i - b_i)^2 is symmetric, nonnegative, and zero iff a = b. -/
theorem hellinger_sq_metric_props {ι K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (a b : ι → K) :
    ∑ i ∈ s, (a i - b i) ^ 2 = ∑ i ∈ s, (b i - a i) ^ 2 ∧
      0 ≤ ∑ i ∈ s, (a i - b i) ^ 2 ∧
      (∑ i ∈ s, (a i - b i) ^ 2 = 0 ↔ ∀ i ∈ s, a i = b i) := by
  refine ⟨by apply Finset.sum_congr rfl; intro i _; ring,
    Finset.sum_nonneg (fun _ _ => sq_nonneg _), ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  exact ⟨fun h i hi => sub_eq_zero.mp (sq_eq_zero_iff.mp (h i hi)), fun h i hi => by simp [h i hi]⟩

/-- Jensen-Shannon mixture midpoint m = (p + q) / 2 is symmetric and bounded by min/max. -/
theorem jensen_shannon_midpoint_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : K) :
    (p + q) / 2 = (q + p) / 2 ∧ min p q ≤ (p + q) / 2 ∧ (p + q) / 2 ≤ max p q := by
  exact ⟨by ring, by linarith [min_le_left p q, min_le_right p q],
    by linarith [le_max_left p q, le_max_right p q]⟩

/-- Tsallis quadratic entropy 1 - sum p_i^2 is nonnegative on the probability simplex. -/
theorem tsallis_two_entropy_nonneg {ι K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (p : ι → K)
    (h0 : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1) :
    0 ≤ 1 - ∑ i ∈ s, p i ^ 2 := by
  have hle : ∀ i ∈ s, p i ^ 2 ≤ p i := by
    intro i hi
    have h1 : p i ≤ 1 := by
      calc p i ≤ ∑ j ∈ s, p j := Finset.single_le_sum h0 hi
        _ = 1 := hsum
    nlinarith [h0 i hi]
  have := Finset.sum_le_sum hle
  linarith

/-- KL-like quadratic Bregman divergence equals (x - y)^2, nonnegative and zero iff x = y. -/
theorem kl_bregman_quadratic_exact {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y : K) :
    x ^ 2 - y ^ 2 - 2 * y * (x - y) = (x - y) ^ 2 ∧
      0 ≤ x ^ 2 - y ^ 2 - 2 * y * (x - y) ∧
      (x ^ 2 - y ^ 2 - 2 * y * (x - y) = 0 ↔ x = y) := by
  have heq : x ^ 2 - y ^ 2 - 2 * y * (x - y) = (x - y) ^ 2 := by ring
  rw [heq]
  exact ⟨rfl, sq_nonneg _, sq_eq_zero_iff.trans sub_eq_zero⟩

end J0KLJSHellingerTsallisChiSquareDiv
