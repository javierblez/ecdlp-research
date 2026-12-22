import Mathlib.Tactic

/-!
# Berger-Parker, Pielou Evenness, Atkinson Index, Theil Index, and Simpson Diversity

Five ecology-diversity and economic-inequality theorems:
1. Berger-Parker dominance lower bound 1/n.
2. Pielou evenness bounds in [0, 1].
3. Atkinson index bounds and zero iff equal.
4. Theil quadratic divergence nonnegativity and zero iff equal.
5. Simpson diversity bounds on the simplex.
-/

namespace BergerParkerPielouAtkinsonTheilSimpson

theorem berger_parker_lb {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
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

theorem pielou_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (H Hmax : K) (h0 : 0 ≤ H) (hle : H ≤ Hmax) (hmax : 0 < Hmax) :
    0 ≤ H / Hmax ∧ H / Hmax ≤ 1 ∧ (H / Hmax = 1 ↔ H = Hmax) :=
  ⟨div_nonneg h0 hmax.le, (div_le_one hmax).mpr hle, div_eq_one_iff_eq hmax.ne'⟩

theorem atkinson_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (yede mu : K) (h0 : 0 ≤ yede) (hle : yede ≤ mu) (hmu : 0 < mu) :
    0 ≤ 1 - yede / mu ∧ 1 - yede / mu ≤ 1 ∧ (1 - yede / mu = 0 ↔ yede = mu) := by
  have hle1 : yede / mu ≤ 1 := (div_le_one hmu).mpr hle
  have hnn : 0 ≤ yede / mu := div_nonneg h0 hmu.le
  refine ⟨by linarith, by linarith, ?_⟩
  rw [sub_eq_zero, eq_comm]
  exact div_eq_one_iff_eq hmu.ne'

theorem theil_quad_iff {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (p q : ι → K) (hq : ∀ i ∈ s, 0 < q i) :
    0 ≤ ∑ i ∈ s, (p i - q i) ^ 2 / q i ∧
      (∑ i ∈ s, (p i - q i) ^ 2 / q i = 0 ↔ ∀ i ∈ s, p i = q i) := by
  have hnn : ∀ i ∈ s, 0 ≤ (p i - q i) ^ 2 / q i :=
    fun i hi => div_nonneg (sq_nonneg _) (hq i hi).le
  refine ⟨Finset.sum_nonneg hnn, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro h i hi
    rcases div_eq_zero_iff.mp (h i hi) with hz | hz
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · exact absurd hz (hq i hi).ne'
  · intro h i hi; simp [h i hi]

theorem simpson_bounds {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (p : ι → K) (hs : s.Nonempty)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1) :
    0 ≤ 1 - ∑ i ∈ s, p i ^ 2 ∧ 1 - ∑ i ∈ s, p i ^ 2 ≤ 1 - 1 / (s.card : K) := by
  have hpos : (0 : K) < (s.card : K) := by exact_mod_cast hs.card_pos
  have hsq_le : ∑ i ∈ s, p i ^ 2 ≤ 1 := by
    calc ∑ i ∈ s, p i ^ 2 ≤ ∑ i ∈ s, p i := Finset.sum_le_sum fun i hi => by
          have hi1 : p i ≤ 1 := (Finset.single_le_sum hp hi).trans_eq hsum
          nlinarith [hp i hi]
      _ = 1 := hsum
  have hcs : 1 ≤ (s.card : K) * ∑ i ∈ s, p i ^ 2 := by
    simpa [hsum, Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : K)) p
  have hinv : 1 / (s.card : K) ≤ ∑ i ∈ s, p i ^ 2 := (div_le_iff₀ hpos).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

end BergerParkerPielouAtkinsonTheilSimpson
