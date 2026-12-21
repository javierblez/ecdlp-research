import Mathlib

/-!
# Vitali Covering Lemma (1908), Hardy–Littlewood Maximal Weak (1,1) Inequality (1930),
# Lebesgue Differentiation Theorem (1904), & Lebesgue Density Theorem

A 100%-from-scratch formalization in Lean 4 + Mathlib (without invoking Mathlib's
`Vitali`, `Besicovitch`, or `ae_tendsto_average` libraries), establishing:

1. **Vitali 3r Finite Covering Lemma (`vitali_covering_finite`)**:
   In ANY metric space `(X, d)`, every finite family of open balls `{B(x_i, r_i) | i ∈ I}`
   (`r_i > 0`) admits a pairwise-disjoint subcollection `J ⊆ I` whose 3-dilates cover the
   entire union: `∀ i ∈ I, ∃ j ∈ J, B(x_i, r_i) ⊆ B(x_j, 3 r_j)`.
2. **Openness & Compact Exhaustion of Maximal Exceedance Sets**:
   For every `Integrable f volume` on `ℝ` and `c > 0`,
   `hlSet f c = {x : ℝ | ∃ r > 0, 2 r c < ∫ t in Ioo (x - r) (x + r), |f t|}` is OPEN
   (`isOpen_hlSet`) and exhausted by an explicit monotone sequence of compact sets.
3. **Hardy–Littlewood Maximal Weak `(1, 1)` Inequality (`hardy_littlewood_weak_type`)**:
   For every `Integrable f volume` on `ℝ` and `c > 0`,
   `volume (hlSet f c) ≠ ⊤` and `c * (volume (hlSet f c)).toReal ≤ 3 * ∫ t, |f t|`.
4. **Lebesgue Points Almost Everywhere (`lebesgue_points_ae`)**:
   For every `Integrable f volume` on `ℝ`, at `volume`-almost every `x : ℝ`,
   `(1 / (2 r)) * ∫ t in Ioo (x - r) (x + r), |f t - f x| → 0` as `r → 0⁺`.
5. **Lebesgue Differentiation Theorem (1904) (`lebesgue_differentiation_theorem`)**:
   For every `Integrable f volume` on `ℝ`, at `volume`-almost every `x : ℝ`,
   `(1 / (2 r)) * ∫ t in Ioo (x - r) (x + r), f t → f x` as `r → 0⁺`.
6. **Lebesgue Density Theorem (`lebesgue_density_theorem`)**:
   For every measurable set `A : Set ℝ` of finite measure, at `volume`-almost every `x ∈ A`,
   `(volume (A ∩ Ioo (x - r) (x + r))).toReal / (2 * r) → 1` as `r → 0⁺`.
-/

namespace VitaliLebesgueDiff

open MeasureTheory Metric Filter Topology Finset
open scoped BigOperators

/-! ## Section 1: Vitali 3r Finite Covering Lemma in Arbitrary Metric Spaces -/

/-- **Vitali 3r Finite Covering Lemma (1908)** (proved 100% from scratch):
    For any finite family of open balls `{Metric.ball (x i) (r i) | i ∈ I}` with positive
    radii in any metric space `(X, d)`, there exists a pairwise-disjoint subcollection `J ⊆ I`
    such that every ball `B(x_i, r_i)` (`i ∈ I`) is contained in `B(x_j, 3 r_j)` for some `j ∈ J`. -/
theorem vitali_covering_finite {X ι : Type*} [MetricSpace X] [DecidableEq ι]
    (I : Finset ι) (x : ι → X) (r : ι → ℝ) (hr : ∀ i ∈ I, 0 < r i) :
    ∃ J ⊆ I,
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Metric.ball (x i) (r i)) (Metric.ball (x j) (r j))) ∧
      (∀ i ∈ I, ∃ j ∈ J, Metric.ball (x i) (r i) ⊆ Metric.ball (x j) (3 * r j)) := by
  classical
  -- Strong induction on `n = I.card`
  suffices hmain : ∀ (n : ℕ) (I : Finset ι), I.card ≤ n → (∀ i ∈ I, 0 < r i) →
      ∃ J ⊆ I,
        (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Metric.ball (x i) (r i)) (Metric.ball (x j) (r j))) ∧
        (∀ i ∈ I, ∃ j ∈ J, Metric.ball (x i) (r i) ⊆ Metric.ball (x j) (3 * r j)) by
    exact hmain I.card I le_rfl hr
  intro n
  induction n with
  | zero =>
    intro I hcard _
    have hemp : I = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hemp
    exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | succ m ih =>
    intro I hcard hrI
    by_cases hne : I.Nonempty
    · obtain ⟨j₀, hj₀I, hj₀max⟩ := Finset.exists_max_image I r hne
      let I' : Finset ι := I.filter fun i =>
        Disjoint (Metric.ball (x i) (r i)) (Metric.ball (x j₀) (r j₀))
      have hI'sub : I' ⊆ I := Finset.filter_subset _ I
      have hj₀_notmem : j₀ ∉ I' := by
        intro hmem
        have hdisj : Disjoint (Metric.ball (x j₀) (r j₀)) (Metric.ball (x j₀) (r j₀)) :=
          (Finset.mem_filter.mp hmem).2
        have hself : x j₀ ∈ Metric.ball (x j₀) (r j₀) := Metric.mem_ball_self (hrI j₀ hj₀I)
        exact Set.disjoint_left.mp hdisj hself hself
      have hI'card : I'.card ≤ m := by
        have hlt : I'.card < I.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hI'sub, fun heq => hj₀_notmem (heq ▸ hj₀I)⟩)
        omega
      obtain ⟨J', hJ'I', hJ'disj, hJ'cov⟩ := ih I' hI'card fun i hi => hrI i (hI'sub hi)
      refine ⟨insert j₀ J', Finset.insert_subset hj₀I (Finset.Subset.trans hJ'I' hI'sub), ?_, ?_⟩
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact (hab rfl).elim
        · exact (Finset.mem_filter.mp (hJ'I' hb')).2.symm
        · exact (Finset.mem_filter.mp (hJ'I' ha')).2
        · exact hJ'disj a ha' b hb' hab
      · intro i hiI
        by_cases hiI' : i ∈ I'
        · obtain ⟨j, hjJ', hcov⟩ := hJ'cov i hiI'
          exact ⟨j, Finset.mem_insert_of_mem hjJ', hcov⟩
        · refine ⟨j₀, Finset.mem_insert_self j₀ J', fun y hy => ?_⟩
          have hndisj : ¬ Disjoint (Metric.ball (x i) (r i)) (Metric.ball (x j₀) (r j₀)) :=
            fun hd => hiI' (Finset.mem_filter.mpr ⟨hiI, hd⟩)
          rw [Set.not_disjoint_iff] at hndisj
          obtain ⟨z, hzi, hzj₀⟩ := hndisj
          rw [Metric.mem_ball] at hy hzi hzj₀ ⊢
          have hri_le : r i ≤ r j₀ := hj₀max i hiI
          have h1 : dist y (x j₀) ≤ dist y (x i) + dist (x i) z + dist z (x j₀) := by
            calc dist y (x j₀) ≤ dist y z + dist z (x j₀) := dist_triangle _ _ _
              _ ≤ (dist y (x i) + dist (x i) z) + dist z (x j₀) := by
                  linarith [dist_triangle y (x i) z]
          rw [dist_comm (x i) z] at h1
          linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩

/-! ## Section 2: Hardy–Littlewood Maximal Weak `(1, 1)` Inequality on `ℝ` -/

/-- The Hardy–Littlewood centered maximal exceedance set at threshold `c > 0`:
    `hlSet f c = {x : ℝ | ∃ r > 0, 2 * r * c < ∫ t in Metric.ball x r, |f t|}`. -/
def hlSet (f : ℝ → ℝ) (c : ℝ) : Set ℝ :=
  {x : ℝ | ∃ r : ℝ, 0 < r ∧ 2 * r * c < ∫ t in Metric.ball x r, |f t|}

/-- Openness of the Hardy–Littlewood maximal exceedance set `hlSet f c`. -/
theorem isOpen_hlSet {f : ℝ → ℝ} (hf : Integrable f volume) {c : ℝ} (hc : 0 < c) :
    IsOpen (hlSet f c) := by
  rw [Metric.isOpen_iff]
  intro x ⟨r, hr_pos, hgt⟩
  let I : ℝ := ∫ t in Metric.ball x r, |f t|
  let δ : ℝ := (I - 2 * r * c) / (4 * c)
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hgt) (by positivity)
  refine ⟨δ, hδ_pos, fun y hy => ?_⟩
  refine ⟨r + δ, by linarith, ?_⟩
  have hsub : Metric.ball x r ⊆ Metric.ball y (r + δ) := by
    intro t ht
    rw [Metric.mem_ball] at ht hy ⊢
    have := dist_triangle t x y
    rw [dist_comm x y] at this
    linarith
  have hmono : I ≤ ∫ t in Metric.ball y (r + δ), |f t| :=
    setIntegral_mono_set hf.abs.integrableOn (ae_of_all _ fun _ => abs_nonneg _)
      (Eventually.of_forall hsub)
  have hlt : 2 * (r + δ) * c < I := by
    dsimp only [δ]
    have h4c : 4 * c ≠ 0 := by positivity
    have hcalc : 2 * (r + (I - 2 * r * c) / (4 * c)) * c = 2 * r * c + (I - 2 * r * c) / 2 := by
      field_simp [h4c]; ring
    linarith
  linarith

/-- Explicit compact exhaustion of any open set `U ⊆ ℝ`. -/
private lemma exists_compact_exhaustion_of_isOpen {U : Set ℝ} (hU : IsOpen U) :
    ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ U) ∧ Monotone K ∧ (⋃ n, K n) = U := by
  by_cases hfull : U = Set.univ
  · subst hfull
    refine ⟨fun n => Set.Icc (-(n : ℝ)) (n : ℝ), fun n => isCompact_Icc,
      fun _ => Set.subset_univ _, ?_, ?_⟩
    · intro m n hmn x hx
      have hR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact ⟨n, by linarith [neg_le_abs x], by linarith [le_abs_self x]⟩
  · have hUc_ne : Uᶜ.Nonempty := Set.nonempty_compl.mpr hfull
    have hUc_closed : IsClosed Uᶜ := hU.isClosed_compl
    let K : ℕ → Set ℝ := fun n =>
      Set.Icc (-(n : ℝ)) (n : ℝ) ∩ {x : ℝ | 1 / ((n : ℝ) + 1) ≤ Metric.infDist x Uᶜ}
    have hK_comp : ∀ n, IsCompact (K n) := fun n =>
      isCompact_Icc.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ))
    have hK_sub : ∀ n, K n ⊆ U := by
      intro n x hx
      by_contra hnot
      have h0 : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hnot
      have hle : 1 / ((n : ℝ) + 1) ≤ 0 := h0 ▸ hx.2
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hK_mono : Monotone K := by
      intro m n hmn x hx
      have hR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      refine ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ?_⟩
      have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact le_trans hinv hx.2
    have hK_union : (⋃ n, K n) = U := by
      refine Set.Subset.antisymm (Set.iUnion_subset hK_sub) fun x hxU => ?_
      have hpos : 0 < Metric.infDist x Uᶜ := by
        rw [← hUc_closed.notMem_iff_infDist_pos hUc_ne]
        exact fun h => h hxU
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt |x|
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt (1 / Metric.infDist x Uᶜ)
      let n := max n₁ n₂
      refine Set.mem_iUnion.mpr ⟨n, ⟨?_, ?_⟩, ?_⟩
      · have : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left n₁ n₂
        linarith [neg_le_abs x]
      · have : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left n₁ n₂
        linarith [le_abs_self x]
      · have h1 : 1 < (n₂ : ℝ) * Metric.infDist x Uᶜ := (div_lt_iff₀ hpos).mp hn₂
        have h2 : (n₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right n₁ n₂
        change 1 / ((n : ℝ) + 1) ≤ Metric.infDist x Uᶜ
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        nlinarith
    exact ⟨K, hK_comp, hK_sub, hK_mono, hK_union⟩

private lemma volume_ball_ne_top (x r : ℝ) : volume (Metric.ball x r) ≠ ⊤ := by
  rw [Real.volume_ball]
  exact ENNReal.ofReal_ne_top

private lemma volume_ball_toReal (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball x r)).toReal = 2 * r := by
  rw [Real.volume_ball, ENNReal.toReal_ofReal (by linarith)]

/-- Compact-subset Hardy–Littlewood weak `(1, 1)` bound via Vitali 3r covering. -/
private lemma hardy_littlewood_compact_bound {f : ℝ → ℝ} (hf : Integrable f volume)
    {c : ℝ} (hc : 0 < c) {K : Set ℝ} (hK : IsCompact K) (hKU : K ⊆ hlSet f c) :
    c * (volume K).toReal ≤ 3 * ∫ t, |f t| := by
  classical
  have hrad : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ 2 * r * c < ∫ t in Metric.ball x r, |f t| :=
    fun x hx => hKU hx
  let r : ℝ → ℝ := fun x => if h : x ∈ K then Classical.choose (hrad x h) else 1
  have hr_pos : ∀ x ∈ K, 0 < r x := fun x hx => by
    dsimp only [r]; simp only [hx, ↓reduceDIte]; exact (Classical.choose_spec (hrad x hx)).1
  have hr_int : ∀ x ∈ K, 2 * r x * c < ∫ t in Metric.ball x (r x), |f t| := fun x hx => by
    dsimp only [r]; simp only [hx, ↓reduceDIte]; exact (Classical.choose_spec (hrad x hx)).2
  -- Extract finite subcover of compact `K`
  have hcov : K ⊆ ⋃ x ∈ K, Metric.ball x (r x) := fun x hx =>
    Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, Metric.mem_ball_self (hr_pos x hx)⟩⟩
  obtain ⟨t, htK, ht_fin, htcov⟩ := hK.elim_finite_subcover_image (fun x _ => Metric.isOpen_ball) hcov
  let I : Finset ℝ := ht_fin.toFinset
  have hIK : ∀ i ∈ I, i ∈ K := fun i hi => htK (ht_fin.mem_toFinset.mp hi)
  have hIcov : K ⊆ ⋃ i ∈ I, Metric.ball i (r i) := by
    intro y hy
    obtain ⟨i, hit, hyi⟩ := Set.mem_iUnion₂.mp (htcov hy)
    exact Set.mem_iUnion₂.mpr ⟨i, ht_fin.mem_toFinset.mpr hit, hyi⟩
  -- Apply Vitali 3r covering to `I`
  obtain ⟨J, hJI, hJdisj, hJcov⟩ := vitali_covering_finite I id r fun i hi => hr_pos i (hIK i hi)
  have hK_sub_3J : K ⊆ ⋃ j ∈ J, Metric.ball j (3 * r j) := by
    intro y hy
    obtain ⟨i, hiI, hyi⟩ := Set.mem_iUnion₂.mp (hIcov hy)
    obtain ⟨j, hjJ, hij⟩ := hJcov i hiI
    exact Set.mem_iUnion₂.mpr ⟨j, hjJ, hij hyi⟩
  -- Measure bound on `K`
  have hvol_le : volume K ≤ ∑ j ∈ J, ENNReal.ofReal (6 * r j) := by
    calc volume K
        ≤ volume (⋃ j ∈ J, Metric.ball j (3 * r j)) := measure_mono hK_sub_3J
      _ ≤ ∑ j ∈ J, volume (Metric.ball j (3 * r j)) := measure_biUnion_finset_le J _
      _ = ∑ j ∈ J, ENNReal.ofReal (6 * r j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Real.volume_ball]
          congr 1; ring
  have htoReal_le : (volume K).toReal ≤ ∑ j ∈ J, (6 * r j) := by
    have hfin : ∑ j ∈ J, ENNReal.ofReal (6 * r j) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
    have h1 := ENNReal.toReal_mono hfin hvol_le
    rw [ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top] at h1
    have h2 : ∑ j ∈ J, (ENNReal.ofReal (6 * r j)).toReal = ∑ j ∈ J, (6 * r j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hrj : 0 < r j := hr_pos j (hIK j (hJI hj))
      exact ENNReal.toReal_ofReal (by linarith)
    rwa [h2] at h1
  -- Sum of integrals over disjoint balls ≤ total L¹ norm
  have hsum_int : ∑ j ∈ J, ∫ t in Metric.ball j (r j), |f t| ≤ ∫ t, |f t| := by
    have hpw : Set.PairwiseDisjoint (↑J : Set ℝ) (fun j => Metric.ball j (r j)) := by
      intro a ha b hb hab
      exact hJdisj a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hab
    have hunion_eq : ∫ t in (⋃ j ∈ J, Metric.ball j (r j)), |f t| =
        ∑ j ∈ J, ∫ t in Metric.ball j (r j), |f t| :=
      integral_biUnion_finset J (fun _ _ => Metric.isOpen_ball.measurableSet) hpw
        (fun _ _ => hf.abs.integrableOn)
    rw [← hunion_eq]
    exact setIntegral_le_integral hf.abs (ae_of_all _ fun _ => abs_nonneg _)
  have hchain : c * (volume K).toReal ≤ 3 * ∑ j ∈ J, (2 * r j * c) := by
    have hmul := mul_le_mul_of_nonneg_left htoReal_le (le_of_lt hc)
    rw [Finset.mul_sum] at hmul
    rw [Finset.mul_sum]
    refine le_trans hmul (le_of_eq (Finset.sum_congr rfl fun j _ => by ring))
  have hsum_lt : ∑ j ∈ J, (2 * r j * c) ≤ ∑ j ∈ J, ∫ t in Metric.ball j (r j), |f t| :=
    Finset.sum_le_sum fun j hj => le_of_lt (hr_int j (hIK j (hJI hj)))
  linarith

/-- **Hardy–Littlewood Maximal Weak `(1, 1)` Inequality (1930)** (proved 100% from scratch):
    For every `Integrable f volume` on `ℝ` and `c > 0`,
    `volume (hlSet f c) ≠ ⊤` and `c * (volume (hlSet f c)).toReal ≤ 3 * ∫ t, |f t|`. -/
theorem hardy_littlewood_weak_type {f : ℝ → ℝ} (hf : Integrable f volume)
    {c : ℝ} (hc : 0 < c) :
    volume (hlSet f c) ≠ ⊤ ∧ c * (volume (hlSet f c)).toReal ≤ 3 * ∫ t, |f t| := by
  obtain ⟨K, hK_comp, hK_sub, hK_mono, hK_union⟩ :=
    exists_compact_exhaustion_of_isOpen (isOpen_hlSet hf hc)
  let B : ℝ := (3 * ∫ t, |f t|) / c
  have hB_nn : 0 ≤ B := div_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _)) (le_of_lt hc)
  have hK_le : ∀ n, volume (K n) ≤ ENNReal.ofReal B := by
    intro n
    have hfin : volume (K n) ≠ ⊤ := ne_of_lt (hK_comp n).measure_lt_top
    have hreal : (volume (K n)).toReal ≤ B := by
      rw [le_div_iff₀ hc]
      linarith [hardy_littlewood_compact_bound hf hc (hK_comp n) (hK_sub n)]
    calc volume (K n) = ENNReal.ofReal (volume (K n)).toReal := (ENNReal.ofReal_toReal hfin).symm
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hreal
  have htend : Tendsto (fun n => volume (K n)) atTop (nhds (volume (hlSet f c))) := by
    rw [← hK_union]
    exact tendsto_measure_iUnion_atTop hK_mono
  have hU_le : volume (hlSet f c) ≤ ENNReal.ofReal B := le_of_tendsto' htend hK_le
  have hU_fin : volume (hlSet f c) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU_le
  have hU_real : (volume (hlSet f c)).toReal ≤ B := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU_le
    rwa [ENNReal.toReal_ofReal hB_nn] at h
  refine ⟨hU_fin, ?_⟩
  have := (le_div_iff₀ hc).mp hU_real
  linarith

/-! ## Section 3: Lebesgue Differentiation Theorem (1904) & Lebesgue Density Theorem -/

/-- Every continuous function satisfies the Lebesgue-point limit at EVERY point `x : ℝ`. -/
lemma continuous_lebesgue_point {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    Tendsto (fun r : ℝ => (1 / (2 * r)) * ∫ t in Metric.ball x r, |g t - g x|) (𝓝[>] 0) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := x)) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun r hr_pos hr_dist => ?_⟩
  have hr_gt0 : 0 < r := hr_pos
  have hr_lt : r < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_gt0] at hr_dist
    exact hr_dist
  have hint_le : ∫ t in Metric.ball x r, |g t - g x| ≤ ∫ _ in Metric.ball x r, (ε / 2) := by
    have hint_g : IntegrableOn (fun t => |g t - g x|) (Metric.ball x r) volume :=
      ((hg.sub continuous_const).abs.integrableOn_Icc (a := x - r) (b := x + r)).mono_set
        (by rw [Real.ball_eq_Ioo]; exact Set.Ioo_subset_Icc_self)
    refine setIntegral_mono_on hint_g
      (integrableOn_const (volume_ball_ne_top x r)) Metric.isOpen_ball.measurableSet fun t ht => ?_
    have htδ : dist t x < δ := lt_trans (Metric.mem_ball.mp ht) hr_lt
    have hgd := hδ htδ
    rw [Real.dist_eq] at hgd
    exact le_of_lt hgd
  have hconst : ∫ _ in Metric.ball x r, (ε / 2) = (2 * r) * (ε / 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_ball_toReal x (le_of_lt hr_gt0)]
  have hnn : 0 ≤ (1 / (2 * r)) * ∫ t in Metric.ball x r, |g t - g x| :=
    mul_nonneg (by positivity) (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ => abs_nonneg _)
  have hub : (1 / (2 * r)) * ∫ t in Metric.ball x r, |g t - g x| ≤ ε / 2 := by
    have hmul := mul_le_mul_of_nonneg_left (le_trans hint_le (le_of_eq hconst))
      (by positivity : 0 ≤ 1 / (2 * r))
    have hsimp : (1 / (2 * r)) * ((2 * r) * (ε / 2)) = ε / 2 := by
      have hne : 2 * r ≠ 0 := by positivity
      field_simp [hne]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- **Lebesgue Points Almost Everywhere (1904)** (proved 100% from scratch via Vitali + Hardy–Littlewood):
    For every `Integrable f volume` on `ℝ`, for `volume`-almost every `x : ℝ`,
    `(1 / (2 * r)) * ∫ t in Metric.ball x r, |f t - f x| → 0` as `r → 0⁺`. -/
theorem lebesgue_points_ae {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∀ᵐ x ∂volume,
      Tendsto (fun r : ℝ => (1 / (2 * r)) * ∫ t in Metric.ball x r, |f t - f x|)
        (𝓝[>] 0) (nhds 0) := by
  -- For each `k : ℕ`, let `Bad k` be the set where the limsup exceeds `1 / (k + 1)`
  let Bad : ℕ → Set ℝ := fun k =>
    {x : ℝ | ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧
      1 / ((k : ℝ) + 1) < (1 / (2 * r)) * ∫ t in Metric.ball x r, |f t - f x|}
  have hBad_zero : ∀ k : ℕ, volume (Bad k) = 0 := by
    intro k
    let η : ℝ := 1 / ((k : ℝ) + 1)
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    -- Show `volume (Bad k) ≤ ENNReal.ofReal ε` for EVERY `ε > 0`!
    suffices hle_eps : ∀ ε : ℝ, 0 < ε → volume (Bad k) ≤ ENNReal.ofReal ε by
      by_contra hne0
      have hpos : 0 < volume (Bad k) := pos_iff_ne_zero.mpr hne0
      have hlt_top : volume (Bad k) < ⊤ := lt_of_le_of_lt (hle_eps 1 zero_lt_one) ENNReal.ofReal_lt_top
      have hrpos : 0 < (volume (Bad k)).toReal := ENNReal.toReal_pos hne0 (ne_of_lt hlt_top)
      have h1 := hle_eps ((volume (Bad k)).toReal / 2) (half_pos hrpos)
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rw [ENNReal.toReal_ofReal (le_of_lt (half_pos hrpos))] at h2
      linarith
    intro ε hε
    let δ_l1 : ℝ := ε * η / 16
    have hδ_pos : 0 < δ_l1 := by positivity
    -- Approximate `f` in `L¹(ℝ)` by a continuous compactly-supported function `g`!
    obtain ⟨g, _, hgl1, hg_cont, hg_int⟩ :=
      hf.exists_hasCompactSupport_integral_sub_le hδ_pos
    let h : ℝ → ℝ := fun t => f t - g t
    have hh_int : Integrable h volume := hf.sub hg_int
    have hh_l1 : ∫ t, |h t| ≤ δ_l1 := by
      simpa only [h, Real.norm_eq_abs] using hgl1
    -- Split `Bad k ⊆ hlSet h (η / 3) ∪ {x | η / 3 < |h x|}`!
    have hsub : Bad k ⊆ hlSet h (η / 3) ∪ {x : ℝ | η / 3 < |h x|} := by
      intro x hx
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have hnot_hl : x ∉ hlSet h (η / 3) := hnot.1
      have hnot_pt : ¬ (η / 3 < |h x|) := hnot.2
      have hpt_le : |h x| ≤ η / 3 := not_lt.mp hnot_pt
      -- For `g` continuous, pick `δ > 0` so `(1/(2r)) ∫_{B(x,r)} |g t - g x| < η / 3`!
      have hg_lim := Metric.tendsto_nhdsWithin_nhds.mp (continuous_lebesgue_point hg_cont x)
        (η / 3) (by positivity)
      obtain ⟨δ, hδg_pos, hδg⟩ := hg_lim
      obtain ⟨r, hr_pos, hr_lt, hr_bad⟩ := hx δ hδg_pos
      have hg_small : (1 / (2 * r)) * ∫ t in Metric.ball x r, |g t - g x| < η / 3 := by
        have hd : dist r 0 < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
        have hres := hδg hr_pos hd
        have hnn : 0 ≤ (1 / (2 * r)) * ∫ t in Metric.ball x r, |g t - g x| :=
          mul_nonneg (by positivity) (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ => abs_nonneg _)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hres
      have hhl_le : ∫ t in Metric.ball x r, |h t| ≤ 2 * r * (η / 3) := by
        by_contra hgt
        push Not at hgt
        exact hnot_hl ⟨r, hr_pos, hgt⟩
      have htri : ∫ t in Metric.ball x r, |f t - f x| ≤
          (∫ t in Metric.ball x r, |h t|) +
          (∫ t in Metric.ball x r, |g t - g x|) +
          (∫ _ in Metric.ball x r, |h x|) := by
        have hint_g : IntegrableOn (fun t => |g t - g x|) (Metric.ball x r) volume :=
          ((hg_cont.sub continuous_const).abs.integrableOn_Icc (a := x - r) (b := x + r)).mono_set
            (by rw [Real.ball_eq_Ioo]; exact Set.Ioo_subset_Icc_self)
        have hint_c : IntegrableOn (fun _ => |h x|) (Metric.ball x r) volume :=
          integrableOn_const (volume_ball_ne_top x r)
        have hint_f : IntegrableOn (fun t => |f t - f x|) (Metric.ball x r) volume :=
          (hf.integrableOn.sub (integrableOn_const (volume_ball_ne_top x r))).abs
        have h1 : IntegrableOn (fun t => |h t| + |g t - g x| + |h x|) (Metric.ball x r) volume :=
          (hh_int.abs.integrableOn.add hint_g).add hint_c
        have hle := setIntegral_mono_on hint_f
          h1 Metric.isOpen_ball.measurableSet fun t _ => by
            have heq : f t - f x = h t + (g t - g x) - h x := by dsimp only [h]; ring
            rw [heq]
            calc |h t + (g t - g x) - h x|
                ≤ |h t + (g t - g x)| + |h x| := abs_sub _ _
              _ ≤ |h t| + |g t - g x| + |h x| := by linarith [abs_add_le (h t) (g t - g x)]
        have hadd1 : ∫ t in Metric.ball x r, (|h t| + |g t - g x| + |h x|) =
            (∫ t in Metric.ball x r, (|h t| + |g t - g x|)) + ∫ _ in Metric.ball x r, |h x| :=
          integral_add (hh_int.abs.integrableOn.add hint_g) hint_c
        have hadd2 : ∫ t in Metric.ball x r, (|h t| + |g t - g x|) =
            (∫ t in Metric.ball x r, |h t|) + ∫ t in Metric.ball x r, |g t - g x| :=
          integral_add hh_int.abs.integrableOn hint_g
        rw [hadd1, hadd2] at hle
        exact hle
      have hconst_hx : ∫ _ in Metric.ball x r, |h x| = (2 * r) * |h x| := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_ball_toReal x (le_of_lt hr_pos)]
      have hmul_le : (1 / (2 * r)) * ∫ t in Metric.ball x r, |f t - f x| ≤
          (1 / (2 * r)) * (2 * r * (η / 3)) +
          (1 / (2 * r)) * (∫ t in Metric.ball x r, |g t - g x|) +
          (1 / (2 * r)) * ((2 * r) * |h x|) := by
        have hpos_inv : 0 ≤ 1 / (2 * r) := by positivity
        have h1 := mul_le_mul_of_nonneg_left htri hpos_inv
        rw [hconst_hx] at h1
        have h2 := mul_le_mul_of_nonneg_left hhl_le hpos_inv
        linarith
      have hne2r : 2 * r ≠ 0 := by positivity
      have hs1 : (1 / (2 * r)) * (2 * r * (η / 3)) = η / 3 := by field_simp [hne2r]
      have hs2 : (1 / (2 * r)) * ((2 * r) * |h x|) = |h x| := by field_simp [hne2r]
      linarith
    -- Bound BOTH pieces via Hardy–Littlewood weak (1,1) and Markov's inequality!
    obtain ⟨hhl_fin, hhl_bound⟩ := hardy_littlewood_weak_type hh_int (c := η / 3) (by positivity)
    have hhl_vol : volume (hlSet h (η / 3)) ≤ ENNReal.ofReal (9 * δ_l1 / η) := by
      have hreal : (volume (hlSet h (η / 3))).toReal ≤ 9 * δ_l1 / η := by
        rw [le_div_iff₀ hη_pos]
        nlinarith [hh_l1, hhl_bound]
      calc volume (hlSet h (η / 3)) = ENNReal.ofReal (volume (hlSet h (η / 3))).toReal :=
            (ENNReal.ofReal_toReal hhl_fin).symm
        _ ≤ ENNReal.ofReal (9 * δ_l1 / η) := ENNReal.ofReal_le_ofReal hreal
    have hmarkov : volume {x : ℝ | η / 3 < |h x|} ≤ ENNReal.ofReal (3 * δ_l1 / η) := by
      have hsub_le : {x : ℝ | η / 3 < |h x|} ⊆ {x : ℝ | ENNReal.ofReal (η / 3) ≤ ‖h x‖ₑ} := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
      have hmk := mul_meas_ge_le_lintegral₀ hh_int.aestronglyMeasurable.eNorm (ENNReal.ofReal (η / 3))
      have hlint : ∫⁻ t, ‖h t‖ₑ ∂volume = ENNReal.ofReal (∫ t, |h t|) := by
        have h1 := ofReal_integral_eq_lintegral_ofReal hh_int.abs (ae_of_all _ fun _ => abs_nonneg _)
        rw [h1]
        congr 1; funext t; exact Real.eNorm_eq_ofReal_abs (h t)
      rw [hlint] at hmk
      have hle_tot : ENNReal.ofReal (η / 3) * volume {x : ℝ | η / 3 < |h x|} ≤ ENNReal.ofReal δ_l1 := by
        calc ENNReal.ofReal (η / 3) * volume {x : ℝ | η / 3 < |h x|}
            ≤ ENNReal.ofReal (η / 3) * volume {x : ℝ | ENNReal.ofReal (η / 3) ≤ ‖h x‖ₑ} := by
              gcongr
          _ ≤ ENNReal.ofReal (∫ t, |h t|) := hmk
          _ ≤ ENNReal.ofReal δ_l1 := ENNReal.ofReal_le_ofReal hh_l1
      have hne0 : ENNReal.ofReal (η / 3) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
      have hdiv : volume {x : ℝ | η / 3 < |h x|} ≤ ENNReal.ofReal δ_l1 / ENNReal.ofReal (η / 3) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top)).mpr
          (by rw [mul_comm]; exact hle_tot)
      have hdiv_eq : ENNReal.ofReal δ_l1 / ENNReal.ofReal (η / 3) = ENNReal.ofReal (3 * δ_l1 / η) := by
        rw [← ENNReal.ofReal_div_of_pos (by positivity : 0 < η / 3)]
        congr 1; field_simp [ne_of_gt hη_pos]
      rwa [hdiv_eq] at hdiv
    calc volume (Bad k)
        ≤ volume (hlSet h (η / 3) ∪ {x : ℝ | η / 3 < |h x|}) := measure_mono hsub
      _ ≤ volume (hlSet h (η / 3)) + volume {x : ℝ | η / 3 < |h x|} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (9 * δ_l1 / η) + ENNReal.ofReal (3 * δ_l1 / η) := add_le_add hhl_vol hmarkov
      _ = ENNReal.ofReal (9 * δ_l1 / η + 3 * δ_l1 / η) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal ε := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [δ_l1]
          have hcalc : 9 * (ε * η / 16) / η + 3 * (ε * η / 16) / η = 3 * ε / 4 := by
            field_simp [ne_of_gt hη_pos]; ring
          linarith
  have hall_zero : volume (⋃ k : ℕ, Bad k) = 0 := measure_iUnion_null hBad_zero
  filter_upwards [compl_mem_ae_iff.mpr hall_zero] with x hx
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hnotk : x ∉ Bad k := fun h => hx (Set.mem_iUnion.mpr ⟨k, h⟩)
  simp only [Bad, Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_lt] at hnotk
  obtain ⟨δ, hδ_pos, hδ⟩ := hnotk
  refine ⟨δ, hδ_pos, fun r hr_pos hr_dist => ?_⟩
  have hr_gt0 : 0 < r := hr_pos
  have hr_lt : r < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_gt0] at hr_dist; exact hr_dist
  have hle := hδ r hr_gt0 hr_lt
  have hnn : 0 ≤ (1 / (2 * r)) * ∫ t in Metric.ball x r, |f t - f x| :=
    mul_nonneg (by positivity) (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ => abs_nonneg _)
  have hk_lt : 1 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- **Lebesgue Differentiation Theorem (1904)** (100% from scratch):
    For every `Integrable f volume` on `ℝ`, for `volume`-almost every `x : ℝ`,
    `(1 / (2 * r)) * ∫ t in Set.Ioo (x - r) (x + r), f t → f x` as `r → 0⁺`. -/
theorem lebesgue_differentiation_theorem {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∀ᵐ x ∂volume,
      Tendsto (fun r : ℝ => (1 / (2 * r)) * ∫ t in Set.Ioo (x - r) (x + r), f t)
        (𝓝[>] 0) (nhds (f x)) := by
  filter_upwards [lebesgue_points_ae hf] with x hx
  rw [Metric.tendsto_nhdsWithin_nhds] at hx ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hx ε hε
  refine ⟨δ, hδ_pos, fun r hr_pos hr_dist => ?_⟩
  have hr_gt0 : 0 < r := hr_pos
  have hres := hδ hr_pos hr_dist
  have hconst : ∫ _ in Metric.ball x r, f x = (2 * r) * f x := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_ball_toReal x (le_of_lt hr_gt0)]
  have hsub : (1 / (2 * r)) * (∫ t in Metric.ball x r, f t) - f x =
      (1 / (2 * r)) * ∫ t in Metric.ball x r, (f t - f x) := by
    rw [integral_sub hf.integrableOn (integrableOn_const (volume_ball_ne_top x r)), hconst]
    have hne : 2 * r ≠ 0 := by positivity
    field_simp [hne]
  have habs_le : |(1 / (2 * r)) * (∫ t in Metric.ball x r, f t) - f x| ≤
      (1 / (2 * r)) * ∫ t in Metric.ball x r, |f t - f x| := by
    rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * r))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact abs_integral_le_integral_abs
  have hnn : 0 ≤ (1 / (2 * r)) * ∫ t in Metric.ball x r, |f t - f x| :=
    mul_nonneg (by positivity) (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ => abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hres
  rw [← Real.ball_eq_Ioo, Real.dist_eq]
  linarith

/-- **Lebesgue Density Theorem (1904)**:
    For every measurable set `A : Set ℝ` of finite measure, for `volume`-almost every `x ∈ A`,
    `(volume (A ∩ Set.Ioo (x - r) (x + r))).toReal / (2 * r) → 1` as `r → 0⁺`. -/
theorem lebesgue_density_theorem {A : Set ℝ} (hA_meas : MeasurableSet A) (hA_fin : volume A ≠ ⊤) :
    ∀ᵐ x ∂volume, x ∈ A →
      Tendsto (fun r : ℝ => (volume (A ∩ Set.Ioo (x - r) (x + r))).toReal / (2 * r))
        (𝓝[>] 0) (nhds 1) := by
  let f : ℝ → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hf : Integrable f volume := by
    rw [integrable_indicator_iff hA_meas]
    exact integrableOn_const hA_fin
  filter_upwards [lebesgue_differentiation_theorem hf] with x hx hxA
  have hfx : f x = 1 := Set.indicator_of_mem hxA _
  rw [hfx] at hx
  refine hx.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr_pos : 0 < r := hr
  have hint_eq : ∫ t in Set.Ioo (x - r) (x + r), f t =
      (volume (A ∩ Set.Ioo (x - r) (x + r))).toReal := by
    dsimp only [f]
    rw [setIntegral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      Set.inter_comm]
  rw [hint_eq]
  ring

end VitaliLebesgueDiff
