import Mathlib.Tactic

/-!
# Berger-Parker, Pielou Evenness, Atkinson Index, Theil Index, and Simpson Diversity

Five ecology-diversity and economic-inequality theorems:
1. Berger-Parker dominance max_i p_i >= 1/n on the simplex (average <= max).
2. Pielou evenness J = H / H_max lies in [0, 1] when 0 <= H <= H_max and H_max > 0.
3. Atkinson inequality index A = 1 - y_ede / mu lies in [0, 1] and vanishes iff y_ede = mu.
4. Theil-style relative excess sum (p_i - q_i)^2 / q_i is nonnegative and vanishes iff p = q.
5. Simpson diversity 1 - sum p_i^2 lies in [0, 1 - 1/n] on the probability simplex.
-/

namespace J0BergerParkerPielouAtkinsonTheilSimpson

/-- Berger-Parker dominance bound: on a nonempty simplex, some share is at least 1 / n. -/
theorem berger_parker_lower {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (p : ι → K) (hs : s.Nonempty) (hsum : ∑ i ∈ s, p i = 1) :
    ∃ i ∈ s, 1 / (s.card : K) ≤ p i := by
  have hpos : (0 : K) < (s.card : K) := by exact_mod_cast hs.card_pos
  by_contra h
  simp only [not_exists, not_and, not_le] at h
  have hlt : ∑ i ∈ s, p i < ∑ _i ∈ s, (1 / (s.card : K)) :=
    Finset.sum_lt_sum_of_nonempty hs h
  have hconst : ∑ _i ∈ s, (1 / (s.card : K)) = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp [hpos.ne']
  linarith

/-- Pielou evenness J = H / Hmax lies in [0, 1] and hits 1 iff H = Hmax. -/
theorem pielou_evenness_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (H Hmax : K) (h0 : 0 ≤ H) (hle : H ≤ Hmax) (hmax : 0 < Hmax) :
    0 ≤ H / Hmax ∧ H / Hmax ≤ 1 ∧ (H / Hmax = 1 ↔ H = Hmax) := by
  refine ⟨div_nonneg h0 hmax.le, (div_le_one hmax).mpr hle, ?_⟩
  exact div_eq_one_iff_eq hmax.ne'

/-- Atkinson index 1 - yede / mu lies in [0, 1] and vanishes iff yede = mu. -/
theorem atkinson_index_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (yede mu : K) (h0 : 0 ≤ yede) (hle : yede ≤ mu) (hmu : 0 < mu) :
    0 ≤ 1 - yede / mu ∧ 1 - yede / mu ≤ 1 ∧ (1 - yede / mu = 0 ↔ yede = mu) := by
  have hle1 : yede / mu ≤ 1 := (div_le_one hmu).mpr hle
  have hnn : 0 ≤ yede / mu := div_nonneg h0 hmu.le
  refine ⟨by linarith, by linarith, ?_⟩
  rw [sub_eq_zero, eq_comm]
  exact div_eq_one_iff_eq hmu.ne'

/-- Theil quadratic divergence sum (p_i - q_i)^2 / q_i >= 0 and vanishes iff p = q. -/
theorem theil_quad_zero_iff {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (p q : ι → K) (hq : ∀ i ∈ s, 0 < q i) :
    0 ≤ ∑ i ∈ s, (p i - q i) ^ 2 / q i ∧
      (∑ i ∈ s, (p i - q i) ^ 2 / q i = 0 ↔ ∀ i ∈ s, p i = q i) := by
  have hnn : ∀ i ∈ s, 0 ≤ (p i - q i) ^ 2 / q i :=
    fun i hi => div_nonneg (sq_nonneg _) (hq i hi).le
  refine ⟨Finset.sum_nonneg hnn, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro h i hi
    have hqne := (hq i hi).ne'
    have hsq : (p i - q i) ^ 2 = 0 := by
      rcases div_eq_zero_iff.mp (h i hi) with hz | hz
      · exact hz
      · exact absurd hz hqne
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h i hi
    simp [h i hi]

/-- Simpson diversity 1 - sum p_i^2 <= 1 - 1/n on the simplex and is nonnegative when 0 <= p_i. -/
theorem simpson_diversity_bounds {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (p : ι → K) (hs : s.Nonempty)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1) :
    0 ≤ 1 - ∑ i ∈ s, p i ^ 2 ∧ 1 - ∑ i ∈ s, p i ^ 2 ≤ 1 - 1 / (s.card : K) := by
  have hpos : (0 : K) < (s.card : K) := by exact_mod_cast hs.card_pos
  have hle1 : ∀ i ∈ s, p i ≤ 1 := by
    intro i hi
    calc p i ≤ ∑ j ∈ s, p j := Finset.single_le_sum hp hi
      _ = 1 := hsum
  have hsq_le : ∑ i ∈ s, p i ^ 2 ≤ 1 := by
    calc ∑ i ∈ s, p i ^ 2 ≤ ∑ i ∈ s, p i := by
          apply Finset.sum_le_sum
          intro i hi
          nlinarith [hp i hi, hle1 i hi]
      _ = 1 := hsum
  have hcs : 1 ≤ (s.card : K) * ∑ i ∈ s, p i ^ 2 := by
    simpa [hsum, Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : K)) p
  have hinv : 1 / (s.card : K) ≤ ∑ i ∈ s, p i ^ 2 := by
    rw [div_le_iff₀ hpos]
    linarith
  exact ⟨by linarith, by linarith⟩

end J0BergerParkerPielouAtkinsonTheilSimpson
