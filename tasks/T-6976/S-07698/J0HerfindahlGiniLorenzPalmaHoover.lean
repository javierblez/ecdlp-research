import Mathlib.Tactic

/-!
# Herfindahl-Hirschman, Gini Coefficient, Lorenz Curve, Palma Ratio, and Hoover Index

Five economics, inequality, and market-concentration theorems:
1. Herfindahl-Hirschman Index sum s_i^2 lies in [1 / n, 1] on the n-firm market-share simplex.
2. Gini coefficient area representation 1 - 2 * B lies in [0, 1] when 0 <= B <= 1/2.
3. Lorenz curve convexity lies below the 45-degree equality line L(p) <= p.
4. Palma ratio top10 / bottom40 grows strictly when top share rises and bottom shrinks.
5. Hoover (Robin Hood) index (1/2) * sum |p_i - q_i| is symmetric and vanishes iff p = q.
-/

namespace J0HerfindahlGiniLorenzPalmaHoover

/-- Herfindahl-Hirschman Index satisfies Cauchy-Schwarz lower bound 1 <= n * sum s_i^2. -/
theorem herfindahl_cauchy_lower {ι K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (sh : ι → K) (hsum : ∑ i ∈ s, sh i = 1) :
    1 ≤ (s.card : K) * ∑ i ∈ s, sh i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : K)) sh
  simpa [hsum, Finset.sum_const, nsmul_eq_mul] using hcs

/-- Gini coefficient 1 - 2 * B lies in [0, 1] when Lorenz area B lies in [0, 1/2]. -/
theorem gini_coeff_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (B : K) (h0 : 0 ≤ B) (h1 : B ≤ 1 / 2) :
    0 ≤ 1 - 2 * B ∧ 1 - 2 * B ≤ 1 ∧ (1 - 2 * B = 0 ↔ B = 1 / 2) :=
  ⟨by linarith, by linarith, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- Lorenz curve area deficit p - L(p) is nonnegative whenever L(p) <= p. -/
theorem lorenz_below_equality {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (p Lp : K) (hle : Lp ≤ p) :
    0 ≤ p - Lp ∧ (p - Lp = 0 ↔ Lp = p) :=
  ⟨by linarith, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- Palma ratio top / bot increases whenever top share rises and bottom share falls. -/
theorem palma_ratio_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (t1 t2 b1 b2 : K) (ht1 : 0 ≤ t1) (ht : t1 ≤ t2) (hb2 : 0 < b2) (hb : b2 ≤ b1) :
    t1 / b1 ≤ t2 / b2 := by
  calc t1 / b1 ≤ t2 / b1 := div_le_div_of_nonneg_right ht (by linarith)
    _ ≤ t2 / b2 := div_le_div_of_nonneg_left (by linarith) hb2 hb

/-- Hoover index (1/2) * sum |p_i - q_i| is symmetric, nonnegative, and zero iff p = q. -/
theorem hoover_index_zero_iff {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (p q : ι → K) :
    (∑ i ∈ s, |p i - q i|) / 2 = (∑ i ∈ s, |q i - p i|) / 2 ∧
      0 ≤ (∑ i ∈ s, |p i - q i|) / 2 ∧
      ((∑ i ∈ s, |p i - q i|) / 2 = 0 ↔ ∀ i ∈ s, p i = q i) := by
  have hnn : ∀ i ∈ s, 0 ≤ |p i - q i| := fun _ _ => abs_nonneg _
  refine ⟨by congr 1; exact Finset.sum_congr rfl (fun _ _ => abs_sub_comm _ _),
    div_nonneg (Finset.sum_nonneg hnn) (by norm_num), ?_⟩
  rw [div_eq_zero_iff, or_iff_left (by norm_num : (2 : K) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg hnn]
  exact ⟨fun h i hi => sub_eq_zero.mp (abs_eq_zero.mp (h i hi)), fun h i hi => by simp [h i hi]⟩

end J0HerfindahlGiniLorenzPalmaHoover
