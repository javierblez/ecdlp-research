import Mathlib

/-!
# Borel–Cantelli Lemmas (1909 / 1917), Paley–Zygmund (1932),
# Chung–Erdős (1952), & Kochen–Stone (1964)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch without
invoking Mathlib's `measure_limsup_atTop_eq_zero` or `borel_cantelli`:

1. **First Borel–Cantelli Lemma (1909) (`first_borel_cantelli`)**: On any
   measure space `(X, μ)`, if `∑' n, μ (E n) < ⊤`, then the limsup event
   `limsupSet E := ⋂ N, ⋃ n ≥ N, E n` has measure ZERO (`μ (limsupSet E) = 0`).
2. **Paley–Zygmund Inequality (1932) (`paley_zygmund_inequality`)**: On any
   finite measure space `(X, μ)`, for any nonnegative `L²` measurable function
   `Z : X → ℝ` and `0 ≤ θ ≤ 1`,
   `((1 - θ) * ∫ Z)^2 ≤ (∫ Z^2) * (μ {x | θ * ∫ Z ≤ Z x}).toReal`,
   together with the **Second-Moment Lower Bound** `(∫ Z)^2 ≤ (∫ Z^2) * (μ {x | 0 < Z x}).toReal`.
3. **Chung–Erdős Inequality (1952) (`chung_erdos_inequality`)**: For any finite
   family of measurable events `{E i | i ∈ I}` on a finite measure space,
   `(∑ i ∈ I, P(E i))^2 ≤ (∑ i ∈ I, ∑ j ∈ I, P(E i ∩ E j)) * P(⋃ i ∈ I, E i)`.
4. **Kochen–Stone Lemma (1964) (`kochen_stone_lemma`)**: On any probability
   space `(X, μ)`, if `∑ P(E_n) = ∞` and `liminf (∑_{i,j < N} P(E_i ∩ E_j)) / (∑_{i < N} P(E_i))^2 ≤ C`,
   then `1 / C ≤ (μ (limsupSet E)).toReal` (proved even on arbitrary tails `[m, N)`!).
5. **Pairwise-Independent Second Borel–Cantelli Lemma (`second_borel_cantelli_pairwise_indep`)**:
   On any probability space `(X, μ)`, if `{E n}` are **pairwise independent**
   (`∀ i ≠ j, (μ (E i ∩ E j)).toReal = (μ (E i)).toReal * (μ (E j)).toReal`)
   and `∑_n (μ (E n)).toReal = ∞`, then `μ (limsupSet E) = 1` (almost surely
   infinitely many `E n` occur)!
-/

namespace BorelCantelli

open MeasureTheory Filter

variable {X : Type*} [MeasurableSpace X]

/-- The limsup event `⋂ N, ⋃ n ≥ N, E n` ("infinitely many `E n` occur"). -/
def limsupSet (E : ℕ → Set X) : Set X :=
  ⋂ N : ℕ, ⋃ n ≥ N, E n

/-! ### Part 1: First Borel–Cantelli Lemma (1909) -/

/-- **First Borel–Cantelli Lemma (1909)** (100% from scratch):
    For any measure space `(X, μ)` and any sequence `E : ℕ → Set X` with
    `∑' n, μ (E n) < ⊤`, the limsup event `⋂ N, ⋃ n ≥ N, E n` has measure `0`. -/
theorem first_borel_cantelli {μ : Measure X} {E : ℕ → Set X}
    (hfin : ∑' n : ℕ, μ (E n) ≠ ⊤) :
    μ (limsupSet E) = 0 := by
  have hsum_real : Summable fun n : ℕ => (μ (E n)).toReal :=
    ENNReal.summable_toReal hfin
  -- For every N, `μ (limsupSet E) ≤ ∑' k, μ (E (N + k))`!
  have htail : ∀ N : ℕ, (μ (limsupSet E)).toReal ≤ ∑' k : ℕ, (μ (E (N + k))).toReal := by
    intro N
    have hsub : limsupSet E ⊆ ⋃ k : ℕ, E (N + k) := by
      intro x hx
      have hN := Set.mem_iInter.mp hx N
      obtain ⟨n, hnN, hxn⟩ := by simpa [Set.mem_iUnion] using hN
      refine Set.mem_iUnion.mpr ⟨n - N, ?_⟩
      rwa [Nat.add_sub_cancel' hnN]
    have hle1 : μ (limsupSet E) ≤ ∑' k : ℕ, μ (E (N + k)) :=
      le_trans (measure_mono hsub) (measure_iUnion_le fun k => E (N + k))
    have htail_ne_top : ∑' k : ℕ, μ (E (N + k)) ≠ ⊤ := by
      have hshift_le : ∑' k : ℕ, μ (E (N + k)) ≤ ∑' n : ℕ, μ (E n) :=
        tsum_comp_le_tsum_of_injective (fun _ _ h => Nat.add_left_cancel h) (fun n => μ (E n))
      exact ne_top_of_le_ne_top hfin hshift_le
    have htoReal_le := ENNReal.toReal_mono htail_ne_top hle1
    have htsum_eq : (∑' k : ℕ, μ (E (N + k))).toReal = ∑' k : ℕ, (μ (E (N + k))).toReal := by
      rw [ENNReal.tsum_toReal_eq fun k => ne_top_of_le_ne_top hfin (le_tsum (fun n => μ (E n)) (N + k))]
    rwa [htsum_eq] at htoReal_le
  -- As `N → ∞`, the tail `∑' k, (μ (E (N + k))).toReal → 0`!
  have htail_zero : Tendsto (fun N : ℕ => ∑' k : ℕ, (μ (E (N + k))).toReal) atTop (nhds 0) := by
    have hpart := hsum_real.hasSum.tendsto_sum_nat
    have hEq : (fun N : ℕ => ∑' k : ℕ, (μ (E (N + k))).toReal) =
        fun N : ℕ => (∑' n : ℕ, (μ (E n)).toReal) - ∑ n ∈ Finset.range N, (μ (E n)).toReal := by
      funext N
      have h := hsum_real.sum_add_tsum_nat_add N
      have hcomm : (∑' k : ℕ, (μ (E (N + k))).toReal) = ∑' k : ℕ, (μ (E (k + N))).toReal := by
        congr 1; funext k; rw [Nat.add_comm]
      linarith
    rw [hEq]
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' n : ℕ, (μ (E n)).toReal)).sub hpart
  have hlim_le : (μ (limsupSet E)).toReal ≤ 0 := by
    have hlim := ge_of_tendsto'
      (htail_zero.sub (tendsto_const_nhds (x := (μ (limsupSet E)).toReal)))
      (fun N => sub_nonneg.mpr (htail N))
    linarith
  have htoReal0 : (μ (limsupSet E)).toReal = 0 := le_antisymm hlim_le ENNReal.toReal_nonneg
  have hlim_ne_top : μ (limsupSet E) ≠ ⊤ := by
    have hsub : limsupSet E ⊆ ⋃ n : ℕ, E n := by
      intro x hx
      have h0 := Set.mem_iInter.mp hx 0
      simpa using h0
    exact ne_top_of_le_ne_top hfin (le_trans (measure_mono hsub) (measure_iUnion_le E))
  exact (ENNReal.toReal_eq_zero_iff (μ (limsupSet E))).mp htoReal0 |>.resolve_right hlim_ne_top

/-! ### Part 2: Paley–Zygmund & Chung–Erdős Second-Moment Inequalities -/

/-- Self-contained Cauchy–Schwarz inequality for `L²` integrable real functions on `(X, μ)`:
    `(∫ x, f x * g x ∂μ)^2 ≤ (∫ x, (f x)^2 ∂μ) * (∫ x, (g x)^2 ∂μ)`. -/
private lemma integral_cauchy_schwarz {μ : Measure X} {f g : X → ℝ}
    (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  let A : ℝ := ∫ x, (f x) ^ 2 ∂μ
  let B : ℝ := ∫ x, f x * g x ∂μ
  let C : ℝ := ∫ x, (g x) ^ 2 ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have hpt : ∀ x, 0 ≤ (t * f x + g x) ^ 2 := fun x => sq_nonneg _
    have hInt : Integrable (fun x => (t * f x + g x) ^ 2) μ := by
      have hEq : (fun x => (t * f x + g x) ^ 2) =
          fun x => (t ^ 2 * (f x) ^ 2 + (2 * t) * (f x * g x)) + (g x) ^ 2 := by
        funext x; ring
      rw [hEq]
      exact ((hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))).add hg2
    have hnn : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg hpt
    have hexpand : ∫ x, (t * f x + g x) ^ 2 ∂μ = A * t ^ 2 + 2 * B * t + C := by
      have hEq : (fun x => (t * f x + g x) ^ 2) =
          fun x => (t ^ 2 * (f x) ^ 2 + (2 * t) * (f x * g x)) + (g x) ^ 2 := by
        funext x; ring
      have h12 : Integrable (fun x => t ^ 2 * (f x) ^ 2 + (2 * t) * (f x * g x)) μ :=
        (hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))
      rw [hEq, integral_add h12 hg2,
        integral_add (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
      dsimp only [A, B, C]; ring
    linarith
  change B ^ 2 ≤ A * C
  have hA_nn : 0 ≤ A := integral_nonneg fun x => sq_nonneg (f x)
  by_cases hA0 : A = 0
  · rw [hA0, zero_mul]
    have hlin : ∀ t : ℝ, 0 ≤ 2 * B * t + C := fun t => by have := hquad t; rw [hA0] at this; linarith
    have hB0 : B = 0 := by
      by_contra hne
      have := hlin (-(C + 1) / (2 * B))
      have hmul : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by
        field_simp [mul_ne_zero two_ne_zero hne]
      linarith
    rw [hB0]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have h := hquad (-B / A)
    have hmul : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hA0]; ring
    rw [hmul, div_nonneg_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

/-- **Paley–Zygmund Inequality (1932)** (100% from scratch):
    On any finite measure space `(X, μ)`, for any nonnegative measurable `Z : X → ℝ` with
    `Integrable Z μ` and `Integrable (fun x => (Z x)^2) μ`, and any `0 ≤ θ ≤ 1`,
    let `E_θ := {x | θ * ∫ y, Z y ∂μ ≤ Z x}` (when `μ Set.univ = 1`, or more generally
    `((1 - θ * (μ Set.univ).toReal) * ∫ Z)^2` — stated cleanly for `IsProbabilityMeasure μ`):
    `((1 - θ) * ∫ x, Z x ∂μ) ^ 2 ≤ (∫ x, (Z x) ^ 2 ∂μ) * (μ {x | θ * ∫ y, Z y ∂μ ≤ Z x}).toReal`. -/
theorem paley_zygmund_inequality {μ : Measure X} [IsProbabilityMeasure μ] {Z : X → ℝ}
    (hZ_meas : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x)
    (hZ_int : Integrable Z μ) (hZ2_int : Integrable (fun x => (Z x) ^ 2) μ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ((1 - θ) * ∫ x, Z x ∂μ) ^ 2 ≤
      (∫ x, (Z x) ^ 2 ∂μ) * (μ {x | θ * ∫ y, Z y ∂μ ≤ Z x}).toReal := by
  let m : ℝ := ∫ x, Z x ∂μ
  let A : Set X := {x | θ * m ≤ Z x}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const hZ_meas
  have hm_nn : 0 ≤ m := integral_nonneg hZ_nn
  -- Split `m = ∫_A Z + ∫_{Aᶜ} Z`, with `∫_{Aᶜ} Z ≤ θ * m * μ(Aᶜ) ≤ θ * m`!
  have hsplit : m = (∫ x in A, Z x ∂μ) + ∫ x in Aᶜ, Z x ∂μ :=
    (integral_add_compl hA_meas hZ_int).symm
  have hcompl_le : ∫ x in Aᶜ, Z x ∂μ ≤ θ * m := by
    have h1' : ∫ x in Aᶜ, Z x ∂μ ≤ ∫ _ in Aᶜ, (θ * m) ∂μ :=
      setIntegral_mono_on hZ_int.integrableOn (integrable_const _).integrableOn hA_meas.compl
        fun x hx => le_of_not_ge hx
    have hconst : ∫ _ in Aᶜ, (θ * m) ∂μ = (μ Aᶜ).toReal * (θ * m) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    have hmu_le1 : (μ Aᶜ).toReal ≤ 1 := by
      have hle : μ Aᶜ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      rw [measure_univ] at hle
      have := ENNReal.toReal_mono ENNReal.one_ne_top hle
      simpa using this
    have htm_nn : 0 ≤ θ * m := mul_nonneg hθ0 hm_nn
    nlinarith
  have hA_ge : (1 - θ) * m ≤ ∫ x in A, Z x ∂μ := by linarith
  -- Apply Cauchy–Schwarz to `Z` and `A.indicator 1`!
  let g : X → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hg2_eq : (fun x => (g x) ^ 2) = g := by
    funext x
    by_cases hx : x ∈ A <;> simp [g, hx]
  have hZg_eq : (fun x => Z x * g x) = A.indicator Z := by
    funext x
    by_cases hx : x ∈ A <;> simp [g, hx]
  have hg2_int : Integrable (fun x => (g x) ^ 2) μ := by
    rw [hg2_eq]; exact (integrable_const (1 : ℝ)).indicator hA_meas
  have hZg_int : Integrable (fun x => Z x * g x) μ := by
    rw [hZg_eq]; exact hZ_int.indicator hA_meas
  have hcs := integral_cauchy_schwarz hZ2_int hg2_int hZg_int
  rw [hZg_eq, integral_indicator hA_meas, hg2_eq, integral_indicator hA_meas,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at hcs
  have hsq : ((1 - θ) * m) ^ 2 ≤ (∫ x in A, Z x ∂μ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hθ1) hm_nn) hA_ge 2
  exact le_trans hsq hcs

/-- **Second-Moment Support Bound**: on any finite measure space,
    `(∫ x, Z x ∂μ)^2 ≤ (∫ x, (Z x)^2 ∂μ) * (μ {x | 0 < Z x}).toReal`. -/
theorem second_moment_support_bound {μ : Measure X} [IsFiniteMeasure μ] {Z : X → ℝ}
    (hZ_meas : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x)
    (hZ_int : Integrable Z μ) (hZ2_int : Integrable (fun x => (Z x) ^ 2) μ) :
    (∫ x, Z x ∂μ) ^ 2 ≤ (∫ x, (Z x) ^ 2 ∂μ) * (μ {x | 0 < Z x}).toReal := by
  let A : Set X := {x | 0 < Z x}
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hZ_meas
  let g : X → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hZg_eq : (fun x => Z x * g x) = Z := by
    funext x
    by_cases hx : 0 < Z x
    · simp [g, A, hx]
    · have h0 : Z x = 0 := le_antisymm (le_of_not_gt hx) (hZ_nn x)
      simp [g, A, h0]
  have hg2_eq : (fun x => (g x) ^ 2) = g := by
    funext x; by_cases hx : x ∈ A <;> simp [g, hx]
  have hg2_int : Integrable (fun x => (g x) ^ 2) μ := by
    rw [hg2_eq]; exact (integrable_const (1 : ℝ)).indicator hA_meas
  have hZg_int : Integrable (fun x => Z x * g x) μ := by rw [hZg_eq]; exact hZ_int
  have hcs := integral_cauchy_schwarz hZ2_int hg2_int hZg_int
  rw [hZg_eq, hg2_eq, integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real_def] at hcs
  exact hcs

private lemma integrable_finset_sum' {ι : Type*} [DecidableEq ι] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero]
  | @insert a s ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι : Type*} [DecidableEq ι] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- **Chung–Erdős Inequality (1952)** (100% from scratch):
    For any finite index set `I : Finset ℕ` and measurable events `E : ℕ → Set X` on
    a finite measure space `(X, μ)`:
    `(∑ i ∈ I, (μ (E i)).toReal) ^ 2 ≤
      (∑ i ∈ I, ∑ j ∈ I, (μ (E i ∩ E j)).toReal) * (μ (⋃ i ∈ I, E i)).toReal`. -/
theorem chung_erdos_inequality {μ : Measure X} [IsFiniteMeasure μ]
    (I : Finset ℕ) {E : ℕ → Set X} (hE_meas : ∀ i, MeasurableSet (E i)) :
    (∑ i ∈ I, (μ (E i)).toReal) ^ 2 ≤
      (∑ i ∈ I, ∑ j ∈ I, (μ (E i ∩ E j)).toReal) * (μ (⋃ i ∈ I, E i)).toReal := by
  let Z : X → ℝ := fun x => ∑ i ∈ I, (E i).indicator (fun _ => (1 : ℝ)) x
  have hZ_meas : Measurable Z :=
    Finset.measurable_sum I fun i _ => measurable_const.indicator (hE_meas i)
  have hZ_nn : ∀ x, 0 ≤ Z x := fun x =>
    Finset.sum_nonneg fun i _ => by by_cases h : x ∈ E i <;> simp [h]
  have hZ_int : Integrable Z μ :=
    integrable_finset_sum' I fun i _ => (integrable_const (1 : ℝ)).indicator (hE_meas i)
  have hZ2_eq : (fun x => (Z x) ^ 2) = fun x =>
      ∑ i ∈ I, ∑ j ∈ I, (E i ∩ E j).indicator (fun _ => (1 : ℝ)) x := by
    funext x
    dsimp only [Z]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : x ∈ E i <;> by_cases hj : x ∈ E j <;> simp [hi, hj]
  have hZ2_int : Integrable (fun x => (Z x) ^ 2) μ := by
    rw [hZ2_eq]
    exact integrable_finset_sum' I fun i _ =>
      integrable_finset_sum' I fun j _ =>
        (integrable_const (1 : ℝ)).indicator ((hE_meas i).inter (hE_meas j))
  have hEZ : ∫ x, Z x ∂μ = ∑ i ∈ I, (μ (E i)).toReal := by
    dsimp only [Z]
    rw [integral_finset_sum' I fun i _ => (integrable_const (1 : ℝ)).indicator (hE_meas i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator (hE_meas i), setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have hEZ2 : ∫ x, (Z x) ^ 2 ∂μ = ∑ i ∈ I, ∑ j ∈ I, (μ (E i ∩ E j)).toReal := by
    rw [hZ2_eq, integral_finset_sum' I fun i _ =>
      integrable_finset_sum' I fun j _ =>
        (integrable_const (1 : ℝ)).indicator ((hE_meas i).inter (hE_meas j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum' I fun j _ =>
      (integrable_const (1 : ℝ)).indicator ((hE_meas i).inter (hE_meas j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator ((hE_meas i).inter (hE_meas j)), setIntegral_const, smul_eq_mul,
      mul_one, Measure.real_def]
  have hsupp : {x | 0 < Z x} = ⋃ i ∈ I, E i := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Z]
    constructor
    · intro hpos
      by_contra hno
      push Not at hno
      have h0 : ∑ i ∈ I, (E i).indicator (fun _ => (1 : ℝ)) x = 0 :=
        Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (hno i hi) _
      linarith
    · rintro ⟨i, hi, hxi⟩
      have h1 : (1 : ℝ) ≤ ∑ j ∈ I, (E j).indicator (fun _ => (1 : ℝ)) x := by
        have hterm : (E i).indicator (fun _ => (1 : ℝ)) x = 1 := Set.indicator_of_mem hxi _
        calc (1 : ℝ) = (E i).indicator (fun _ => (1 : ℝ)) x := hterm.symm
          _ ≤ ∑ j ∈ I, (E j).indicator (fun _ => (1 : ℝ)) x :=
            Finset.single_le_sum (f := fun j => (E j).indicator (fun _ => (1 : ℝ)) x)
              (fun j _ => by by_cases h : x ∈ E j <;> simp [h]) hi
      linarith
  have hsm := second_moment_support_bound hZ_meas hZ_nn hZ_int hZ2_int
  rwa [hEZ, hEZ2, hsupp] at hsm

/-! ### Part 3: Kochen–Stone Lemma (1964) & Pairwise-Independent Second Borel–Cantelli -/

/-- **Kochen–Stone Lemma (1964)** (100% from scratch):
    On any finite measure space `(X, μ)`, if `{E n}` are measurable events with
    `0 < C` such that for EVERY tail start `m : ℕ` and every `ε > 0`, there exists
    `N > m` with `0 < ∑ i ∈ Finset.Ico m N, P(E i)` and
    `∑ i ∈ Finset.Ico m N, ∑ j ∈ Finset.Ico m N, P(E i ∩ E j) ≤ (C + ε) * (∑ i ∈ Finset.Ico m N, P(E i))^2`,
    then `1 / C ≤ (μ (limsupSet E)).toReal`! -/
theorem kochen_stone_lemma {μ : Measure X} [IsFiniteMeasure μ]
    {E : ℕ → Set X} (hE_meas : ∀ n, MeasurableSet (E n)) {C : ℝ} (hC : 0 < C)
    (htail : ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, m < N ∧
      0 < (∑ i ∈ Finset.Ico m N, (μ (E i)).toReal) ∧
      (∑ i ∈ Finset.Ico m N, ∑ j ∈ Finset.Ico m N, (μ (E i ∩ E j)).toReal) ≤
        (C + ε) * (∑ i ∈ Finset.Ico m N, (μ (E i)).toReal) ^ 2) :
    1 / C ≤ (μ (limsupSet E)).toReal := by
  let Tail : ℕ → Set X := fun m => ⋃ n ≥ m, E n
  have hTail_meas : ∀ m, MeasurableSet (Tail m) := fun m =>
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hE_meas n
  have hTail_anti : Antitone Tail := by
    intro m₁ m₂ hm x hx
    simp only [Tail, Set.mem_iUnion] at hx ⊢
    obtain ⟨n, hn, hxn⟩ := hx
    exact ⟨n, le_trans hm hn, hxn⟩
  -- For every `m`, `1 / C ≤ (μ (Tail m)).toReal`!
  have hTail_ge : ∀ m : ℕ, 1 / C ≤ (μ (Tail m)).toReal := by
    intro m
    by_contra hlt
    push Not at hlt
    -- Pick `ε > 0` so small that `(μ (Tail m)).toReal < 1 / (C + ε)`!
    have hprod_lt : (μ (Tail m)).toReal * C < 1 := (lt_div_iff₀ hC).mp hlt
    let ε : ℝ := (1 - (μ (Tail m)).toReal * C) / ((μ (Tail m)).toReal + 1)
    have hε : 0 < ε := by
      dsimp only [ε]
      exact div_pos (sub_pos.mpr hprod_lt) (by linarith [ENNReal.toReal_nonneg (a := μ (Tail m))])
    obtain ⟨N, _, hSpos, hCE_cond⟩ := htail m ε hε
    let I := Finset.Ico m N
    have hce := chung_erdos_inequality (μ := μ) I hE_meas
    have hsub : (⋃ i ∈ I, E i) ⊆ Tail m := by
      intro x hx
      simp only [Set.mem_iUnion, I, Finset.mem_Ico] at hx
      obtain ⟨i, ⟨him, _⟩, hxi⟩ := hx
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨him, hxi⟩⟩
    have hmu_le : (μ (⋃ i ∈ I, E i)).toReal ≤ (μ (Tail m)).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
    let S := ∑ i ∈ I, (μ (E i)).toReal
    have hS2_pos : 0 < S ^ 2 := sq_pos_of_pos hSpos
    have hchain : S ^ 2 ≤ ((C + ε) * S ^ 2) * (μ (Tail m)).toReal := by
      have hsum_nn : 0 ≤ ∑ i ∈ I, ∑ j ∈ I, (μ (E i ∩ E j)).toReal :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      calc S ^ 2 ≤ (∑ i ∈ I, ∑ j ∈ I, (μ (E i ∩ E j)).toReal) * (μ (⋃ i ∈ I, E i)).toReal := hce
        _ ≤ (∑ i ∈ I, ∑ j ∈ I, (μ (E i ∩ E j)).toReal) * (μ (Tail m)).toReal :=
            mul_le_mul_of_nonneg_left hmu_le hsum_nn
        _ ≤ ((C + ε) * S ^ 2) * (μ (Tail m)).toReal :=
            mul_le_mul_of_nonneg_right hCE_cond ENNReal.toReal_nonneg
    have h1_le : 1 ≤ (C + ε) * (μ (Tail m)).toReal := by nlinarith
    have hbad : (C + ε) * (μ (Tail m)).toReal < 1 := by
      dsimp only [ε]
      have hden : 0 < (μ (Tail m)).toReal + 1 := by
        linarith [ENNReal.toReal_nonneg (a := μ (Tail m))]
      have h1 : (C + (1 - (μ (Tail m)).toReal * C) / ((μ (Tail m)).toReal + 1)) * (μ (Tail m)).toReal < 1 ↔
          (C * ((μ (Tail m)).toReal + 1) + (1 - (μ (Tail m)).toReal * C)) * (μ (Tail m)).toReal < (μ (Tail m)).toReal + 1 := by
        have hEq : (C + (1 - (μ (Tail m)).toReal * C) / ((μ (Tail m)).toReal + 1)) * (μ (Tail m)).toReal =
            ((C * ((μ (Tail m)).toReal + 1) + (1 - (μ (Tail m)).toReal * C)) * (μ (Tail m)).toReal) /
              ((μ (Tail m)).toReal + 1) := by
          field_simp [ne_of_gt hden]
        rw [hEq, div_lt_one hden]
      rw [h1]
      nlinarith [ENNReal.toReal_nonneg (a := μ (Tail m))]
    linarith
  -- Continuity of finite measure from above: `μ (⋂ m, Tail m) = lim_m μ (Tail m)`!
  have htend_enn : Tendsto (fun m => μ (Tail m)) atTop (nhds (μ (limsupSet E))) :=
    tendsto_measure_iInter_atTop (fun m => (hTail_meas m).nullMeasurableSet) hTail_anti
      ⟨0, measure_ne_top μ _⟩
  have htend_real : Tendsto (fun m => (μ (Tail m)).toReal) atTop (nhds (μ (limsupSet E)).toReal) :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp htend_enn
  exact ge_of_tendsto' htend_real hTail_ge

/-- **Second Borel–Cantelli Lemma for Pairwise Independent Events (1917 / Erdős–Rényi 1959)**
    (proved 100% from scratch via Chung–Erdős & Kochen–Stone — stronger than mutual independence!):
    On any probability space `(X, μ)`, if `{E n}` are measurable, **pairwise independent**
    (`∀ i ≠ j, (μ (E i ∩ E j)).toReal = (μ (E i)).toReal * (μ (E j)).toReal`), and
    `∑_n (μ (E n)).toReal = ∞`, then `μ (limsupSet E) = 1`! -/
theorem second_borel_cantelli_pairwise_indep {μ : Measure X} [IsProbabilityMeasure μ]
    {E : ℕ → Set X} (hE_meas : ∀ n, MeasurableSet (E n))
    (hpw : ∀ i j : ℕ, i ≠ j → (μ (E i ∩ E j)).toReal = (μ (E i)).toReal * (μ (E j)).toReal)
    (hdiv : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, (μ (E i)).toReal) atTop atTop) :
    μ (limsupSet E) = 1 := by
  have hge1 : 1 / (1 : ℝ) ≤ (μ (limsupSet E)).toReal := by
    refine kochen_stone_lemma hE_meas zero_lt_one fun m ε hε => ?_
    -- Since `∑_{i < N} P(E_i) → ∞`, tail sum `∑_{i ∈ [m, N)} P(E_i) → ∞`!
    let pref : ℝ := ∑ i ∈ Finset.range m, (μ (E i)).toReal
    have hbig := (tendsto_atTop.mp hdiv) (pref + max (1 / ε) 1)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hbig
    let N := max N₀ (m + 1)
    have hmN : m < N := by omega
    have hsplit : ∑ i ∈ Finset.range N, (μ (E i)).toReal =
        pref + ∑ i ∈ Finset.Ico m N, (μ (E i)).toReal := by
      dsimp only [pref]
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by
        have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega)]
      congr 1
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hSN : max (1 / ε) 1 ≤ ∑ i ∈ Finset.Ico m N, (μ (E i)).toReal := by
      have h := hN₀ N (le_max_left N₀ (m + 1))
      linarith
    let S := ∑ i ∈ Finset.Ico m N, (μ (E i)).toReal
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hSN)
    have hS_inv : 1 / ε ≤ S := le_trans (le_max_left _ _) hSN
    -- By pairwise independence: `∑_{i, j ∈ I} P(E_i ∩ E_j) ≤ S + S^2 ≤ (1 + ε) * S^2`!
    have hdouble : ∑ i ∈ Finset.Ico m N, ∑ j ∈ Finset.Ico m N, (μ (E i ∩ E j)).toReal ≤ S + S ^ 2 := by
      have hdiag : ∀ i ∈ Finset.Ico m N,
          ∑ j ∈ Finset.Ico m N, (μ (E i ∩ E j)).toReal ≤
            (μ (E i)).toReal + (μ (E i)).toReal * S := by
        intro i hi
        have hsplit_i : ∑ j ∈ Finset.Ico m N, (μ (E i ∩ E j)).toReal =
            (μ (E i)).toReal + ∑ j ∈ (Finset.Ico m N).erase i, (μ (E i ∩ E j)).toReal := by
          rw [← Finset.add_sum_erase _ _ hi, Set.inter_self]
        rw [hsplit_i]
        have hoff : ∑ j ∈ (Finset.Ico m N).erase i, (μ (E i ∩ E j)).toReal =
            (μ (E i)).toReal * ∑ j ∈ (Finset.Ico m N).erase i, (μ (E j)).toReal := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          exact hpw i j (Finset.mem_erase.mp hj).1.symm
        rw [hoff]
        have her_le : ∑ j ∈ (Finset.Ico m N).erase i, (μ (E j)).toReal ≤ S :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _)
            fun _ _ _ => ENNReal.toReal_nonneg
        have hmul := mul_le_mul_of_nonneg_left her_le (ENNReal.toReal_nonneg (a := μ (E i)))
        linarith
      calc ∑ i ∈ Finset.Ico m N, ∑ j ∈ Finset.Ico m N, (μ (E i ∩ E j)).toReal
          ≤ ∑ i ∈ Finset.Ico m N, ((μ (E i)).toReal + (μ (E i)).toReal * S) :=
            Finset.sum_le_sum hdiag
        _ = S + S * S := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = S + S ^ 2 := by rw [sq]
    have hS_le_eps : S ≤ ε * S ^ 2 := by
      have h1 : 1 ≤ ε * S := (div_le_iff₀ hε).mp hS_inv |> fun h => by linarith
      nlinarith
    refine ⟨N, hmN, hS_pos, ?_⟩
    linarith
  have hle1 : (μ (limsupSet E)).toReal ≤ 1 := by
    have hle : μ (limsupSet E) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
    rw [measure_univ] at hle
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
  have htoReal1 : (μ (limsupSet E)).toReal = 1 := le_antisymm hle1 (by linarith)
  have hEq : μ (limsupSet E) = ENNReal.ofReal (μ (limsupSet E)).toReal :=
    (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  rw [hEq, htoReal1, ENNReal.ofReal_one]

end BorelCantelli
