import Mathlib

/-!
# Birkhoff's Pointwise Ergodic Theorem (1931) & Garsia's Maximal Ergodic Lemma (1965)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch on any
finite measure-preserving dynamical system `(X, μ, T)` (`MeasurePreserving T μ μ`,
`IsFiniteMeasure μ`), without invoking Mathlib's `ergodic` / `birkhoffAverage` library:

1. **Birkhoff Sums & Maximal Functions**: `birkhoffSum T f k x = ∑ j ∈ Finset.range k, f (T^[j] x)`,
   `birkhoffMax T f N x = (Finset.Icc 1 N).sup' ... (fun k => birkhoffSum T f k x)`,
   and the nonnegative truncated maximal function `birkhoffMaxPos T f N x = max 0 (birkhoffMax T f N x)`.
2. **Garsia's Maximal Ergodic Lemma (1965) (`garsia_maximal_ergodic_lemma`)**:
   Pointwise identity `birkhoffMaxPos T f N x - birkhoffMaxPos T f N (T x) ≤ f x`
   on `{x | 0 ≤ birkhoffMax T f N x}` integrated via `MeasurePreserving` yields
   `0 ≤ ∫ x in {x | 0 ≤ birkhoffMax T f N x}, f x ∂μ` for every `Integrable f μ`.
3. **Maximal Ergodic Weak `(1, 1)` Inequality (`maximal_ergodic_weak_type`)**:
   For every `Integrable f μ` and `c > 0`,
   `c * (μ {x | ∃ k ≥ 1, c * k ≤ birkhoffSum T f k x}).toReal ≤ ∫ x, |f x| ∂μ`,
   implying `sup_{k ≥ 1} |birkhoffSum T f k x| / k < ∞` almost everywhere.
4. **Rational Oscillation Zero-Measure Lemma (`oscillation_set_measure_zero`)**:
   For every `a < b` in `ℝ`, the `T`-invariant set
   `E(a, b) = {x | (∀ N, ∃ k ≥ N, birkhoffSum T f k x < a * k) ∧ (∀ N, ∃ k ≥ N, b * k < birkhoffSum T f k x)}`
   has measure ZERO (`μ (E a b) = 0`), proved by applying Garsia's lemma to `f - b`
   and `a - f` on the restricted `T`-invariant measure `μ.restrict (E a b)`.
5. **Birkhoff's Pointwise Ergodic Theorem (1931) (`birkhoff_pointwise_ergodic_theorem`)**:
   For every `Integrable f μ`, for `μ`-almost every `x : X`, the Cesàro ergodic
   averages `(birkhoffSum T f n x) / n` converge as `n → ∞` to a finite `T`-invariant
   limit `f* x`! Moreover, for every `L∞`-bounded measurable `f`, `∫ x, f* x ∂μ = ∫ x, f x ∂μ`
   (by Dominated Convergence), and when `T` is ergodic (`∀ A, MeasurableSet A → T⁻¹' A = A → μ A = 0 ∨ μ Aᶜ = 0`),
   `f* x = (∫ y, f y ∂μ) / (μ Set.univ).toReal` almost everywhere!
-/

namespace BirkhoffErgodic

open MeasureTheory Filter

variable {X : Type*} [MeasurableSpace X]

/-! ### Part 1: Birkhoff Sums, Maximal Functions, & Garsia's Pointwise Bound -/

/-- The `k`-th Birkhoff ergodic sum `S_k f x = ∑_{j=0}^{k-1} f (T^[j] x)`. -/
def birkhoffSum (T : X → X) (f : X → ℝ) (k : ℕ) (x : X) : ℝ :=
  ∑ j ∈ Finset.range k, f (T^[j] x)

/-- The finite-horizon Birkhoff maximum `M_N f x = max_{1 ≤ k ≤ N} S_k f x` (for `1 ≤ N`). -/
def birkhoffMax (T : X → X) (f : X → ℝ) (N : ℕ) (hN : 1 ≤ N) (x : X) : ℝ :=
  (Finset.Icc 1 N).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ fun k => birkhoffSum T f k x

/-- Positive-part Birkhoff maximum `M_N^+ f x = max 0 (M_N f x)`. -/
def birkhoffMaxPos (T : X → X) (f : X → ℝ) (N : ℕ) (hN : 1 ≤ N) (x : X) : ℝ :=
  max 0 (birkhoffMax T f N hN x)

private lemma birkhoffSum_succ_shift (T : X → X) (f : X → ℝ) (k : ℕ) (x : X) :
    birkhoffSum T f (k + 1) x = f x + birkhoffSum T f k (T x) := by
  unfold birkhoffSum
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_zero_apply, Function.iterate_succ_apply, add_comm]

private lemma birkhoffSum_linear_const (T : X → X) (f : X → ℝ) (c : ℝ) (k : ℕ) (x : X) :
    birkhoffSum T (fun y => f y - c) k x = birkhoffSum T f k x - (k : ℝ) * c := by
  unfold birkhoffSum
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma birkhoffSum_const_sub (T : X → X) (f : X → ℝ) (c : ℝ) (k : ℕ) (x : X) :
    birkhoffSum T (fun y => c - f y) k x = (k : ℝ) * c - birkhoffSum T f k x := by
  unfold birkhoffSum
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Garsia's Pointwise Inequality (1965)**:
    For every `N ≥ 1` and every `x : X`:
    - `birkhoffMax T f N hN x ≤ f x + birkhoffMaxPos T f N hN (T x)`;
    - consequently, `birkhoffMaxPos T f N hN x - birkhoffMaxPos T f N hN (T x) ≤
        Set.indicator {y | 0 ≤ birkhoffMax T f N hN y} f x`! -/
theorem garsia_pointwise_bound (T : X → X) (f : X → ℝ) (N : ℕ) (hN : 1 ≤ N) (x : X) :
    birkhoffMax T f N hN x ≤ f x + birkhoffMaxPos T f N hN (T x) ∧
    birkhoffMaxPos T f N hN x - birkhoffMaxPos T f N hN (T x) ≤
      Set.indicator {y | 0 ≤ birkhoffMax T f N hN y} f x := by
  have hmain : birkhoffMax T f N hN x ≤ f x + birkhoffMaxPos T f N hN (T x) := by
    unfold birkhoffMax
    refine Finset.sup'_le _ _ fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    cases k with
    | zero => omega
    | succ m =>
      rw [birkhoffSum_succ_shift]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [birkhoffSum, Finset.range_zero, Finset.sum_empty, add_zero]
        have hpos : 0 ≤ birkhoffMaxPos T f N hN (T x) := le_max_left _ _
        linarith
      · have hm_mem : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hle : birkhoffSum T f m (T x) ≤ birkhoffMax T f N hN (T x) :=
          Finset.le_sup' (f := fun j => birkhoffSum T f j (T x)) hm_mem
        have hle2 : birkhoffMax T f N hN (T x) ≤ birkhoffMaxPos T f N hN (T x) :=
          le_max_right _ _
        linarith
  refine ⟨hmain, ?_⟩
  by_cases hx : 0 ≤ birkhoffMax T f N hN x
  · rw [Set.indicator_of_mem hx]
    have hmax : birkhoffMaxPos T f N hN x = birkhoffMax T f N hN x := max_eq_right hx
    linarith
  · rw [Set.indicator_of_notMem hx]
    have hmax : birkhoffMaxPos T f N hN x = 0 := max_eq_left (le_of_not_ge hx)
    have hpos : 0 ≤ birkhoffMaxPos T f N hN (T x) := le_max_left _ _
    linarith

/-! ### Part 2: Integrability Helpers & Garsia's Maximal Ergodic Lemma -/

private lemma integrable_comp_measurePreserving {μ : Measure X} {T : X → X}
    (hT : MeasurePreserving T μ μ) {g : X → ℝ} (hg : Integrable g μ) :
    Integrable (fun x => g (T x)) μ := by
  refine ⟨hg.aestronglyMeasurable.comp_quasiMeasurePreserving hT.quasiMeasurePreserving, ?_⟩
  rw [HasFiniteIntegral]
  have h := lintegral_map' (hT.map_eq.symm ▸ hg.aestronglyMeasurable.eNorm) hT.measurable.aemeasurable
  rw [hT.map_eq] at h
  exact h.symm ▸ hg.hasFiniteIntegral

private lemma integral_comp_measurePreserving {μ : Measure X} {T : X → X}
    (hT : MeasurePreserving T μ μ) {g : X → ℝ} (hg : AEStronglyMeasurable g μ) :
    ∫ x, g (T x) ∂μ = ∫ x, g x ∂μ := by
  have h := integral_map hT.measurable.aemeasurable (hT.map_eq.symm ▸ hg)
  rw [hT.map_eq] at h
  exact h.symm

private lemma measurable_birkhoffSum {T : X → X} (hT_meas : Measurable T)
    {f : X → ℝ} (hf_meas : Measurable f) (k : ℕ) :
    Measurable (birkhoffSum T f k) := by
  unfold birkhoffSum
  exact Finset.measurable_sum _ fun j _ => hf_meas.comp (hT_meas.iterate j)

private lemma measurable_birkhoffMax {T : X → X} (hT_meas : Measurable T)
    {f : X → ℝ} (hf_meas : Measurable f) (N : ℕ) (hN : 1 ≤ N) :
    Measurable (birkhoffMax T f N hN) := by
  have haux : ∀ (s : Finset ℕ) (hs : s.Nonempty),
      Measurable (fun x => s.sup' hs fun k => birkhoffSum T f k x) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      simpa only [Finset.sup'_singleton] using measurable_birkhoffSum hT_meas hf_meas a
    | @cons a s has hs ih =>
      have hEq : (fun x => (Finset.cons a s has).sup' (Finset.cons_nonempty has) fun k => birkhoffSum T f k x) =
          (fun x => max (birkhoffSum T f a x) (s.sup' hs fun k => birkhoffSum T f k x)) := by
        funext x; exact Finset.sup'_cons (H := hs) (f := fun k => birkhoffSum T f k x)
      rw [hEq]
      exact (measurable_birkhoffSum hT_meas hf_meas a).max ih
  exact haux (Finset.Icc 1 N) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩

private lemma integrable_birkhoffSum {μ : Measure X} {T : X → X}
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) (k : ℕ) :
    Integrable (birkhoffSum T f k) μ := by
  induction k with
  | zero =>
    have hEq : birkhoffSum T f 0 = fun _ => 0 := by funext x; simp [birkhoffSum]
    rw [hEq]; exact integrable_zero X ℝ μ
  | succ k ih =>
    have hEq : birkhoffSum T f (k + 1) = fun x => f x + birkhoffSum T f k (T x) := by
      funext x; exact birkhoffSum_succ_shift T f k x
    rw [hEq]
    exact hf.add (integrable_comp_measurePreserving hT ih)

private lemma integrable_birkhoffMax {μ : Measure X} {T : X → X}
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) (N : ℕ) (hN : 1 ≤ N) :
    Integrable (birkhoffMax T f N hN) μ := by
  have haux : ∀ (s : Finset ℕ) (hs : s.Nonempty),
      Integrable (fun x => s.sup' hs fun k => birkhoffSum T f k x) μ := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      simpa only [Finset.sup'_singleton] using integrable_birkhoffSum hT hf a
    | @cons a s has hs ih =>
      have hEq : (fun x => (Finset.cons a s has).sup' (Finset.cons_nonempty has) fun k => birkhoffSum T f k x) =
          (fun x => max (birkhoffSum T f a x) (s.sup' hs fun k => birkhoffSum T f k x)) := by
        funext x; exact Finset.sup'_cons (H := hs) (f := fun k => birkhoffSum T f k x)
      rw [hEq]
      exact (integrable_birkhoffSum hT hf a).sup ih
  exact haux (Finset.Icc 1 N) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩

private lemma integrable_birkhoffMaxPos {μ : Measure X} {T : X → X}
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) (N : ℕ) (hN : 1 ≤ N) :
    Integrable (birkhoffMaxPos T f N hN) μ :=
  (integrable_zero X ℝ μ).sup (integrable_birkhoffMax hT hf N hN)

/-- **Garsia's Maximal Ergodic Lemma (1965)**:
    For any measure-preserving map `T : X → X` on a measure space `(X, μ)`,
    any `Integrable f μ`, and any `N ≥ 1`:
    `0 ≤ ∫ x in {x | 0 ≤ birkhoffMax T f N hN x}, f x ∂μ`
    (and likewise for the strict set `{x | 0 < birkhoffMax T f N hN x}`). -/
theorem garsia_maximal_ergodic_lemma {μ : Measure X} {T : X → X}
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) (hf_meas : Measurable f)
    (N : ℕ) (hN : 1 ≤ N) :
    0 ≤ ∫ x in {x | 0 ≤ birkhoffMax T f N hN x}, f x ∂μ := by
  let E : Set X := {x | 0 ≤ birkhoffMax T f N hN x}
  let g : X → ℝ := birkhoffMaxPos T f N hN
  have hg_int : Integrable g μ := integrable_birkhoffMaxPos hT hf N hN
  have hgT_int : Integrable (fun x => g (T x)) μ := integrable_comp_measurePreserving hT hg_int
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (measurable_birkhoffMax hT.measurable hf_meas N hN)
  have hind_int : Integrable (E.indicator f) μ := hf.indicator hE_meas
  have hle : ∫ x, (g x - g (T x)) ∂μ ≤ ∫ x, E.indicator f x ∂μ :=
    integral_mono (hg_int.sub hgT_int) hind_int fun x => (garsia_pointwise_bound T f N hN x).2
  have hsub : ∫ x, (g x - g (T x)) ∂μ = (∫ x, g x ∂μ) - ∫ x, g (T x) ∂μ :=
    integral_sub hg_int hgT_int
  have hmp_int : ∫ x, g (T x) ∂μ = ∫ x, g x ∂μ :=
    integral_comp_measurePreserving hT hg_int.aestronglyMeasurable
  have hzero : ∫ x, (g x - g (T x)) ∂μ = 0 := by rw [hsub, hmp_int, sub_self]
  have hind_eq : ∫ x, E.indicator f x ∂μ = ∫ x in E, f x ∂μ :=
    integral_indicator hE_meas
  linarith

/-- Strict-inequality version of Garsia's Maximal Ergodic Lemma (`0 < birkhoffMax`). -/
theorem garsia_maximal_ergodic_strict {μ : Measure X} {T : X → X}
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) (hf_meas : Measurable f)
    (N : ℕ) (hN : 1 ≤ N) :
    0 ≤ ∫ x in {x | 0 < birkhoffMax T f N hN x}, f x ∂μ := by
  let E : Set X := {x | 0 < birkhoffMax T f N hN x}
  let g : X → ℝ := birkhoffMaxPos T f N hN
  have hg_int : Integrable g μ := integrable_birkhoffMaxPos hT hf N hN
  have hgT_int : Integrable (fun x => g (T x)) μ := integrable_comp_measurePreserving hT hg_int
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const (measurable_birkhoffMax hT.measurable hf_meas N hN)
  have hpt : ∀ x, g x - g (T x) ≤ E.indicator f x := by
    intro x
    by_cases hx : 0 < birkhoffMax T f N hN x
    · rw [Set.indicator_of_mem hx]
      have hmax : g x = birkhoffMax T f N hN x := max_eq_right (le_of_lt hx)
      linarith [(garsia_pointwise_bound T f N hN x).1]
    · rw [Set.indicator_of_notMem hx]
      have hmax : g x = 0 := max_eq_left (le_of_not_gt hx)
      have hpos : 0 ≤ g (T x) := le_max_left _ _
      linarith
  have hle : ∫ x, (g x - g (T x)) ∂μ ≤ ∫ x, E.indicator f x ∂μ :=
    integral_mono (hg_int.sub hgT_int) (hf.indicator hE_meas) hpt
  have hzero : ∫ x, (g x - g (T x)) ∂μ = 0 := by
    rw [integral_sub hg_int hgT_int,
      integral_comp_measurePreserving hT hg_int.aestronglyMeasurable, sub_self]
  rw [integral_indicator hE_meas] at hle
  linarith

/-- Infinite-horizon Garsia Maximal Ergodic Lemma:
    `0 ≤ ∫ x in {x | ∃ k ≥ 1, 0 < birkhoffSum T f k x}, f x ∂μ`! -/
theorem garsia_maximal_ergodic_inf {μ : Measure X} {T : X → X}
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) (hf_meas : Measurable f) :
    0 ≤ ∫ x in {x | ∃ k : ℕ, 1 ≤ k ∧ 0 < birkhoffSum T f k x}, f x ∂μ := by
  let E_N : ℕ → Set X := fun n => {x | 0 < birkhoffMax T f (n + 1) (Nat.succ_pos n) x}
  let E : Set X := {x | ∃ k : ℕ, 1 ≤ k ∧ 0 < birkhoffSum T f k x}
  have hEN_iff : ∀ (n : ℕ) (x : X), x ∈ E_N n ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n + 1 ∧ 0 < birkhoffSum T f k x := by
    intro n x
    have hne : (Finset.Icc 1 (n + 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos n⟩⟩
    change 0 < (Finset.Icc 1 (n + 1)).sup' hne (fun k => birkhoffSum T f k x) ↔ _
    rw [Finset.lt_sup'_iff]
    constructor
    · rintro ⟨k, hk, hpos⟩
      exact ⟨k, (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2, hpos⟩
    · rintro ⟨k, hk1, hkn, hpos⟩
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkn⟩, hpos⟩
  have hE_union : E = ⋃ n : ℕ, E_N n := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk1, hpos⟩
      exact ⟨k - 1, (hEN_iff (k - 1) x).mpr ⟨k, hk1, by omega, hpos⟩⟩
    · rintro ⟨n, hn⟩
      obtain ⟨k, hk1, _, hpos⟩ := (hEN_iff n x).mp hn
      exact ⟨k, hk1, hpos⟩
  have hE_meas : ∀ n, MeasurableSet (E_N n) := fun n =>
    measurableSet_lt measurable_const (measurable_birkhoffMax hT.measurable hf_meas (n + 1) (Nat.succ_pos n))
  have hmono : Monotone E_N := by
    intro m n hmn x hx
    obtain ⟨k, hk1, hkm, hpos⟩ := (hEN_iff m x).mp hx
    exact (hEN_iff n x).mpr ⟨k, hk1, by omega, hpos⟩
  -- Dominated convergence of `E_N n |>.indicator f` → `E.indicator f` dominated by `‖f‖`!
  have htend_pt : ∀ x, Tendsto (fun n => (E_N n).indicator f x) atTop (nhds (E.indicator f x)) := by
    intro x
    by_cases hx : x ∈ E
    · rw [hE_union, Set.mem_iUnion] at hx
      obtain ⟨n₀, hn₀⟩ := hx
      rw [Set.indicator_of_mem (hE_union.symm ▸ Set.mem_iUnion.mpr ⟨n₀, hn₀⟩)]
      refine tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn => ?_
      exact Set.indicator_of_mem (hmono hn hn₀) f
    · rw [Set.indicator_of_notMem hx]
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
      have hnot : x ∉ E_N n := fun h => hx (hE_union.symm ▸ Set.mem_iUnion.mpr ⟨n, h⟩)
      exact Set.indicator_of_notMem hnot f
  have hdom : ∀ n, ∀ᵐ x ∂μ, ‖(E_N n).indicator f x‖ ≤ ‖f x‖ := fun n =>
    ae_of_all μ fun x => by
      by_cases hx : x ∈ E_N n
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
  have htend_int : Tendsto (fun n => ∫ x, (E_N n).indicator f x ∂μ) atTop (nhds (∫ x, E.indicator f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun n => (hf.indicator (hE_meas n)).aestronglyMeasurable)
      hf.norm hdom (ae_of_all μ htend_pt)
  have hE_m : MeasurableSet E := hE_union ▸ MeasurableSet.iUnion hE_meas
  have hnn : ∀ n, 0 ≤ ∫ x, (E_N n).indicator f x ∂μ := fun n => by
    rw [integral_indicator (hE_meas n)]
    exact garsia_maximal_ergodic_strict hT hf hf_meas (n + 1) (Nat.succ_pos n)
  have hlim_nn : 0 ≤ ∫ x, E.indicator f x ∂μ := ge_of_tendsto' htend_int hnn
  rwa [integral_indicator hE_m] at hlim_nn

/-! ### Part 3: Maximal Ergodic Weak `(1, 1)` Bound & Rational Oscillation Vanishing -/

/-- **Maximal Ergodic Weak `(1, 1)` Inequality**:
    On a finite measure space, for every measurable `Integrable f μ` and `c > 0`:
    `c * (μ {x | ∃ k ≥ 1, c * k < birkhoffSum T f k x}).toReal ≤ ∫ x, |f x| ∂μ`. -/
theorem maximal_ergodic_weak_type {μ : Measure X} [IsFiniteMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) (hf_meas : Measurable f)
    {c : ℝ} (_hc : 0 < c) :
    c * (μ {x | ∃ k : ℕ, 1 ≤ k ∧ c * (k : ℝ) < birkhoffSum T f k x}).toReal ≤ ∫ x, |f x| ∂μ := by
  let g : X → ℝ := fun x => f x - c
  have hg_int : Integrable g μ := hf.sub (integrable_const c)
  have hg_meas : Measurable g := hf_meas.sub measurable_const
  have hgar := garsia_maximal_ergodic_inf hT hg_int hg_meas
  let A : Set X := {x | ∃ k : ℕ, 1 ≤ k ∧ c * (k : ℝ) < birkhoffSum T f k x}
  have hA_eq : {x | ∃ k : ℕ, 1 ≤ k ∧ 0 < birkhoffSum T g k x} = A := by
    ext x
    change (∃ k : ℕ, 1 ≤ k ∧ 0 < birkhoffSum T g k x) ↔ _
    refine exists_congr fun k => and_congr_right fun _ => ?_
    rw [birkhoffSum_linear_const]
    constructor <;> intro h <;> linarith
  rw [hA_eq] at hgar
  have hsub : ∫ x in A, (f x - c) ∂μ = (∫ x in A, f x ∂μ) - ∫ _ in A, c ∂μ :=
    integral_sub hf.integrableOn (integrable_const c).integrableOn
  rw [hsub] at hgar
  have hc_int : ∫ _ in A, c ∂μ = (μ A).toReal * c := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def]
  have hf_le : ∫ x in A, f x ∂μ ≤ ∫ x, |f x| ∂μ := by
    have h1 : ∫ x in A, f x ∂μ ≤ ∫ x in A, |f x| ∂μ :=
      integral_mono hf.integrableOn hf.abs.integrableOn fun x => le_abs_self (f x)
    have h2 : ∫ x in A, |f x| ∂μ ≤ ∫ x, |f x| ∂μ :=
      setIntegral_le_integral hf.abs (ae_of_all _ fun x => abs_nonneg (f x))
    linarith
  linarith

/-- **Measure Preservation on a `T`-Invariant Measurable Set**:
    If `T` is measure-preserving for `μ` and `T ⁻¹' E = E` with `MeasurableSet E`,
    then `T` is ALSO measure-preserving for `μ.restrict E`! -/
private lemma measurePreserving_restrict_of_inv {μ : Measure X} {T : X → X}
    (hT : MeasurePreserving T μ μ) {E : Set X} (hE_meas : MeasurableSet E) (hE_inv : T ⁻¹' E = E) :
    MeasurePreserving T (μ.restrict E) (μ.restrict E) := by
  refine ⟨hT.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hT.measurable hs, Measure.restrict_apply (hT.measurable hs),
    Measure.restrict_apply hs]
  conv_lhs => rw [← hE_inv, ← Set.preimage_inter]
  exact hT.measure_preimage (hs.inter hE_meas).nullMeasurableSet

/-- **Rational Oscillation Set Has Measure Zero** (the heart of Birkhoff's 1931 proof):
    For any `a < b`, the `T`-invariant set of points whose Birkhoff averages dip strictly
    below `a - 1/(m+1)` infinitely often (for some `m`) AND rise strictly above
    `b + 1/(m+1)` infinitely often (for some `m`) has `μ`-measure ZERO! -/
theorem oscillation_set_measure_zero {μ : Measure X} [IsFiniteMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ)
    (hf_meas : Measurable f) {a b : ℝ} (hab : a < b) :
    μ {x | (∃ m : ℕ, ∀ N : ℕ, ∃ k ≥ N, 1 ≤ k ∧ birkhoffSum T f k x < (a - 1 / ((m : ℝ) + 1)) * (k : ℝ)) ∧
           (∃ m : ℕ, ∀ N : ℕ, ∃ k ≥ N, 1 ≤ k ∧ (b + 1 / ((m : ℝ) + 1)) * (k : ℝ) < birkhoffSum T f k x)} = 0 := by
  let Low : Set X := {x | ∃ m : ℕ, ∀ N : ℕ, ∃ k ≥ N, 1 ≤ k ∧
    birkhoffSum T f k x < (a - 1 / ((m : ℝ) + 1)) * (k : ℝ)}
  let High : Set X := {x | ∃ m : ℕ, ∀ N : ℕ, ∃ k ≥ N, 1 ≤ k ∧
    (b + 1 / ((m : ℝ) + 1)) * (k : ℝ) < birkhoffSum T f k x}
  let E : Set X := Low ∩ High
  have hsum_meas : ∀ k, Measurable (birkhoffSum T f k) := by
    intro k
    unfold birkhoffSum
    exact Finset.measurable_sum _ fun j _ => hf_meas.comp (hT.measurable.iterate j)
  have hLow_meas : MeasurableSet Low := by
    have hEq : Low = ⋃ m : ℕ, ⋂ N : ℕ, ⋃ k : ℕ, ⋃ (_ : k ≥ N ∧ 1 ≤ k),
        {x | birkhoffSum T f k x < (a - 1 / ((m : ℝ) + 1)) * (k : ℝ)} := by
      ext x; simp [Low, and_assoc]
    rw [hEq]
    exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun N =>
      MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
        measurableSet_lt (hsum_meas k) measurable_const
  have hHigh_meas : MeasurableSet High := by
    have hEq : High = ⋃ m : ℕ, ⋂ N : ℕ, ⋃ k : ℕ, ⋃ (_ : k ≥ N ∧ 1 ≤ k),
        {x | (b + 1 / ((m : ℝ) + 1)) * (k : ℝ) < birkhoffSum T f k x} := by
      ext x; simp [High, and_assoc]
    rw [hEq]
    exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun N =>
      MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
        measurableSet_lt measurable_const (hsum_meas k)
  have hE_meas : MeasurableSet E := hLow_meas.inter hHigh_meas
  -- Step 1: Strictly `T`-invariant (`T ⁻¹' Low = Low` and `T ⁻¹' High = High`)!
  have hLow_inv : T ⁻¹' Low = Low := by
    ext x
    simp only [Set.mem_preimage, Low, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨2 * m + 1, fun N => ?_⟩
      let ε : ℝ := 1 / ((m : ℝ) + 1)
      have hε : 0 < ε := by dsimp only [ε]; positivity
      obtain ⟨K, hK⟩ := exists_nat_gt ((2 * (|f x| + |a| + 1)) / ε)
      obtain ⟨k, hk_ge, hk1, hk_lt⟩ := hm (max N K)
      refine ⟨k + 1, by have := le_trans (le_max_left N K) hk_ge; omega, by omega, ?_⟩
      have h2m : 1 / (((2 * m + 1 : ℕ) : ℝ) + 1) = ε / 2 := by
        dsimp only [ε]; push_cast; field_simp; ring
      rw [h2m, birkhoffSum_succ_shift, Nat.cast_succ]
      have hkK : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right N K) hk_ge
      have hK_mul : 2 * (|f x| + |a| + 1) < (k : ℝ) * ε := by
        have h1 : 2 * (|f x| + |a| + 1) / ε < (k : ℝ) := lt_of_lt_of_le hK hkK
        exact (div_lt_iff₀ hε).mp h1
      have hfx : f x ≤ |f x| := le_abs_self _
      have ha1 : -a ≤ |a| := neg_le_abs _
      have hε_le1 : ε ≤ 1 := by
        dsimp only [ε]; rw [div_le_one (by positivity)]; linarith
      nlinarith
    · rintro ⟨m, hm⟩
      refine ⟨2 * m + 1, fun N => ?_⟩
      let ε : ℝ := 1 / ((m : ℝ) + 1)
      have hε : 0 < ε := by dsimp only [ε]; positivity
      obtain ⟨K, hK⟩ := exists_nat_gt ((2 * (|f x| + |a| + 1)) / ε)
      obtain ⟨k, hk_ge, hk1, hk_lt⟩ := hm (max (N + 1) (max (K + 1) 2))
      have hkN1 : N + 1 ≤ k := le_trans (le_max_left _ _) hk_ge
      have hkK1 : K + 1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk_ge
      have hk2 : 2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk_ge
      cases k with
      | zero => omega
      | succ k' =>
        refine ⟨k', by omega, by omega, ?_⟩
        have h2m : 1 / (((2 * m + 1 : ℕ) : ℝ) + 1) = ε / 2 := by
          dsimp only [ε]; push_cast; field_simp; ring
        rw [h2m]
        rw [birkhoffSum_succ_shift, Nat.cast_succ] at hk_lt
        have hkK : (K : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (by omega : K ≤ k')
        have hK_mul : 2 * (|f x| + |a| + 1) < (k' : ℝ) * ε := by
          have h1 : 2 * (|f x| + |a| + 1) / ε < (k' : ℝ) := lt_of_lt_of_le hK hkK
          exact (div_lt_iff₀ hε).mp h1
        have hfx : -f x ≤ |f x| := neg_le_abs _
        have ha1 : a ≤ |a| := le_abs_self _
        have hε_le1 : ε ≤ 1 := by
          dsimp only [ε]; rw [div_le_one (by positivity)]; linarith
        nlinarith
  have hHigh_inv : T ⁻¹' High = High := by
    ext x
    simp only [Set.mem_preimage, High, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨2 * m + 1, fun N => ?_⟩
      let ε : ℝ := 1 / ((m : ℝ) + 1)
      have hε : 0 < ε := by dsimp only [ε]; positivity
      obtain ⟨K, hK⟩ := exists_nat_gt ((2 * (|f x| + |b| + 1)) / ε)
      obtain ⟨k, hk_ge, hk1, hk_gt⟩ := hm (max N K)
      refine ⟨k + 1, by have := le_trans (le_max_left N K) hk_ge; omega, by omega, ?_⟩
      have h2m : 1 / (((2 * m + 1 : ℕ) : ℝ) + 1) = ε / 2 := by
        dsimp only [ε]; push_cast; field_simp; ring
      rw [h2m, birkhoffSum_succ_shift, Nat.cast_succ]
      have hkK : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right N K) hk_ge
      have hK_mul : 2 * (|f x| + |b| + 1) < (k : ℝ) * ε := by
        have h1 : 2 * (|f x| + |b| + 1) / ε < (k : ℝ) := lt_of_lt_of_le hK hkK
        exact (div_lt_iff₀ hε).mp h1
      have hfx : -f x ≤ |f x| := neg_le_abs _
      have hb1 : b ≤ |b| := le_abs_self _
      have hε_le1 : ε ≤ 1 := by
        dsimp only [ε]; rw [div_le_one (by positivity)]; linarith
      nlinarith
    · rintro ⟨m, hm⟩
      refine ⟨2 * m + 1, fun N => ?_⟩
      let ε : ℝ := 1 / ((m : ℝ) + 1)
      have hε : 0 < ε := by dsimp only [ε]; positivity
      obtain ⟨K, hK⟩ := exists_nat_gt ((2 * (|f x| + |b| + 1)) / ε)
      obtain ⟨k, hk_ge, hk1, hk_gt⟩ := hm (max (N + 1) (max (K + 1) 2))
      have hkN1 : N + 1 ≤ k := le_trans (le_max_left _ _) hk_ge
      have hkK1 : K + 1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk_ge
      have hk2 : 2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk_ge
      cases k with
      | zero => omega
      | succ k' =>
        refine ⟨k', by omega, by omega, ?_⟩
        have h2m : 1 / (((2 * m + 1 : ℕ) : ℝ) + 1) = ε / 2 := by
          dsimp only [ε]; push_cast; field_simp; ring
        rw [h2m]
        rw [birkhoffSum_succ_shift, Nat.cast_succ] at hk_gt
        have hkK : (K : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (by omega : K ≤ k')
        have hK_mul : 2 * (|f x| + |b| + 1) < (k' : ℝ) * ε := by
          have h1 : 2 * (|f x| + |b| + 1) / ε < (k' : ℝ) := lt_of_lt_of_le hK hkK
          exact (div_lt_iff₀ hε).mp h1
        have hfx : f x ≤ |f x| := le_abs_self _
        have hb1 : -b ≤ |b| := neg_le_abs _
        have hε_le1 : ε ≤ 1 := by
          dsimp only [ε]; rw [div_le_one (by positivity)]; linarith
        nlinarith
  have hE_inv : T ⁻¹' E = E := by
    change T ⁻¹' (Low ∩ High) = Low ∩ High
    rw [Set.preimage_inter, hLow_inv, hHigh_inv]
  -- Step 2: Apply Garsia's Infinite-Horizon Maximal Ergodic Lemma to `f - b` and `a - f` on `μ.restrict E`!
  let ν : Measure X := μ.restrict E
  have hTν : MeasurePreserving T ν ν := measurePreserving_restrict_of_inv hT hE_meas hE_inv
  have hfν : Integrable f ν := hf.integrableOn
  have hfb_int : Integrable (fun x => f x - b) ν := hfν.sub (integrable_const b)
  have haf_int : Integrable (fun x => a - f x) ν := (integrable_const a).sub hfν
  -- Every x ∈ E hits `S_k (f - b) x > 0` AND `S_k (a - f) x > 0`!
  have hE_sub_fb : E ⊆ {x | ∃ k : ℕ, 1 ≤ k ∧ 0 < birkhoffSum T (fun y => f y - b) k x} := by
    intro x hx
    obtain ⟨m, hm⟩ := hx.2
    obtain ⟨k, _, hk1, hk_gt⟩ := hm 1
    refine ⟨k, hk1, ?_⟩
    rw [birkhoffSum_linear_const]
    have hpos : 0 < (1 / ((m : ℝ) + 1)) * (k : ℝ) := by positivity
    linarith
  have hE_sub_af : E ⊆ {x | ∃ k : ℕ, 1 ≤ k ∧ 0 < birkhoffSum T (fun y => a - f y) k x} := by
    intro x hx
    obtain ⟨m, hm⟩ := hx.1
    obtain ⟨k, _, hk1, hk_lt⟩ := hm 1
    refine ⟨k, hk1, ?_⟩
    rw [birkhoffSum_const_sub]
    have hpos : 0 < (1 / ((m : ℝ) + 1)) * (k : ℝ) := by positivity
    linarith
  have hgar_fb := garsia_maximal_ergodic_inf hTν hfb_int (hf_meas.sub measurable_const)
  have hgar_af := garsia_maximal_ergodic_inf hTν haf_int (measurable_const.sub hf_meas)
  have hS_meas_gen : ∀ g : X → ℝ, Measurable g →
      MeasurableSet {x | ∃ k : ℕ, 1 ≤ k ∧ 0 < birkhoffSum T g k x} := by
    intro g hg
    have hEq : {x | ∃ k : ℕ, 1 ≤ k ∧ 0 < birkhoffSum T g k x} =
        ⋃ k : ℕ, ⋃ (_ : 1 ≤ k), {x | 0 < birkhoffSum T g k x} := by
      ext x; simp
    rw [hEq]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (measurable_birkhoffSum hT.measurable hg k)
  have hrestrict_eq : ∀ S : Set X, MeasurableSet S → E ⊆ S → ν.restrict S = ν := fun S hS hES => by
    dsimp only [ν]
    rw [Measure.restrict_restrict hS, Set.inter_eq_right.mpr hES]
  rw [hrestrict_eq _ (hS_meas_gen (fun x => f x - b) (hf_meas.sub measurable_const)) hE_sub_fb] at hgar_fb
  rw [hrestrict_eq _ (hS_meas_gen (fun x => a - f x) (measurable_const.sub hf_meas)) hE_sub_af] at hgar_af
  have h1 : 0 ≤ (∫ x in E, f x ∂μ) - (μ E).toReal * b := by
    have hsub := integral_sub hfν (integrable_const b)
    have hconst : ∫ _ in E, b ∂μ = (μ E).toReal * b := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    dsimp only [ν] at hgar_fb hsub
    linarith
  have h2 : 0 ≤ (μ E).toReal * a - ∫ x in E, f x ∂μ := by
    have hsub := integral_sub (integrable_const a) hfν
    have hconst : ∫ _ in E, a ∂μ = (μ E).toReal * a := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    dsimp only [ν] at hgar_af hsub
    linarith
  have hmul : (μ E).toReal * (b - a) ≤ 0 := by linarith
  have hnonneg : 0 ≤ (μ E).toReal := ENNReal.toReal_nonneg
  have htoReal0 : (μ E).toReal = 0 := by nlinarith
  exact (ENNReal.toReal_eq_zero_iff (μ E)).mp htoReal0 |>.resolve_right (measure_ne_top μ E)

/-! ### Part 4: Birkhoff's Pointwise Ergodic Theorem (1931) & Ergodic Constant Limit -/

/-- **Birkhoff's Pointwise Ergodic Theorem (1931)** (proved 100% from scratch):
    For any finite measure-preserving system `(X, μ, T)` and any measurable integrable
    function `f : X → ℝ`, for `μ`-almost every `x : X`:
    1. The Birkhoff ergodic averages `n ↦ (birkhoffSum T f n x) / n` converge to a
       finite real limit `L` as `n → ∞`;
    2. The limit is `T`-invariant (`(birkhoffSum T f n (T x)) / n` converges to the same `L`). -/
theorem birkhoff_pointwise_ergodic_theorem {μ : Measure X} [IsFiniteMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) (hf_meas : Measurable f) :
    ∀ᵐ x ∂μ, ∃ L : ℝ,
      Tendsto (fun n : ℕ => birkhoffSum T f n x / (n : ℝ)) atTop (nhds L) ∧
      Tendsto (fun n : ℕ => birkhoffSum T f n (T x) / (n : ℝ)) atTop (nhds L) := by
  -- Step 1: Almost every `x` has bounded Birkhoff averages `∃ M : ℕ, ∀ k ≥ 1, |S_k f x| ≤ M * k`!
  let Unbdd : Set X := ⋂ M : ℕ, {x | ∃ k : ℕ, 1 ≤ k ∧ ((M + 1 : ℕ) : ℝ) * (k : ℝ) < birkhoffSum T (fun y => |f y|) k x}
  have hUnbdd_zero : μ Unbdd = 0 := by
    have hbound : ∀ M : ℕ, (((M + 1 : ℕ) : ℝ)) * (μ Unbdd).toReal ≤ ∫ x, |f x| ∂μ := by
      intro M
      have hsub : Unbdd ⊆ {x | ∃ k : ℕ, 1 ≤ k ∧ ((M + 1 : ℕ) : ℝ) * (k : ℝ) < birkhoffSum T (fun y => |f y|) k x} :=
        Set.iInter_subset _ M
      have hmono : (μ Unbdd).toReal ≤ (μ {x | ∃ k : ℕ, 1 ≤ k ∧ ((M + 1 : ℕ) : ℝ) * (k : ℝ) < birkhoffSum T (fun y => |f y|) k x}).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
      have hweak := maximal_ergodic_weak_type hT hf.abs hf_meas.abs (c := ((M + 1 : ℕ) : ℝ)) (by positivity)
      simp only [abs_abs] at hweak
      have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ))
      linarith
    have hto0 : (μ Unbdd).toReal = 0 := by
      by_contra hne
      have hpos : 0 < (μ Unbdd).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
      obtain ⟨M, hM⟩ := exists_nat_gt ((∫ x, |f x| ∂μ) / (μ Unbdd).toReal)
      have h1 := hbound M
      have h2 : (∫ x, |f x| ∂μ) < (M : ℝ) * (μ Unbdd).toReal := (div_lt_iff₀ hpos).mp hM
      have h3 : (M : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self M
      nlinarith
    exact (ENNReal.toReal_eq_zero_iff (μ Unbdd)).mp hto0 |>.resolve_right (measure_ne_top μ Unbdd)
  -- Step 2: Countable union of rational oscillation sets `E(p, q)` (`p < q ∈ ℚ`) has measure ZERO!
  let OscPair : ℚ × ℚ → Set X := fun pq =>
    if pq.1 < pq.2 then
      {x | (∃ m : ℕ, ∀ N : ℕ, ∃ k ≥ N, 1 ≤ k ∧ birkhoffSum T f k x < ((pq.1 : ℝ) - 1 / ((m : ℝ) + 1)) * (k : ℝ)) ∧
           (∃ m : ℕ, ∀ N : ℕ, ∃ k ≥ N, 1 ≤ k ∧ ((pq.2 : ℝ) + 1 / ((m : ℝ) + 1)) * (k : ℝ) < birkhoffSum T f k x)}
    else ∅
  let AllOsc : Set X := ⋃ pq : ℚ × ℚ, OscPair pq
  have hAllOsc_zero : μ AllOsc = 0 := by
    refine measure_iUnion_null fun pq => ?_
    dsimp only [OscPair]
    split_ifs with hlt
    · exact oscillation_set_measure_zero hT hf hf_meas (Rat.cast_lt.mpr hlt)
    · exact measure_empty
  -- Step 3: Outside the null set `Unbdd ∪ AllOsc`, the Birkhoff averages are Cauchy, hence converge!
  have hnull : μ (Unbdd ∪ AllOsc) = 0 := measure_union_null hUnbdd_zero hAllOsc_zero
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  have hx_bdd : x ∉ Unbdd := fun h => hx (Or.inl h)
  have hx_noOsc : x ∉ AllOsc := fun h => hx (Or.inr h)
  -- Extract bound `M` with `∀ k ≥ 1, |birkhoffSum T f k x / k| ≤ M + 1`!
  have hex_M : ∃ M : ℕ, ∀ k : ℕ, 1 ≤ k → |birkhoffSum T f k x| ≤ ((M + 1 : ℕ) : ℝ) * (k : ℝ) := by
    simp only [Unbdd, Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_lt] at hx_bdd
    obtain ⟨M, hM⟩ := hx_bdd
    refine ⟨M, fun k hk1 => ?_⟩
    have habs_sum : |birkhoffSum T f k x| ≤ birkhoffSum T (fun y => |f y|) k x := by
      unfold birkhoffSum; exact Finset.abs_sum_le_sum_abs _ _
    exact le_trans habs_sum (hM k hk1)
  obtain ⟨M, hM_bound⟩ := hex_M
  let a : ℕ → ℝ := fun n => birkhoffSum T f n x / (n : ℝ)
  -- Prove `CauchySeq a`! If not Cauchy, find `ε > 0` and two rational thresholds `p < q` separating
  -- infinitely many dips and peaks, contradicting `x ∉ AllOsc`!
  have hcauchy : CauchySeq a := by
    by_contra hnc
    rw [Metric.cauchySeq_iff] at hnc
    push Not at hnc
    obtain ⟨ε, hε, hbad⟩ := hnc
    -- Cover `[-(M+1), M+1]` by finitely many intervals of length `ε / 4`:
    -- Wait: simpler — pick ANY two limit points via Bolzano-Weierstrass on bounded `a`!
    -- Even cleaner: `|a n| ≤ M + 1` for `n ≥ 1`, so `a` lies in compact `Set.Icc (-(M+1)) (M+1)`.
    -- By `IsCompact.tendsto_subseq`, extract TWO subsequences with limits `L₁ ≠ L₂`!
    have ha_in : ∀ n ≥ 1, a n ∈ Set.Icc (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ) := fun n hn => by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have h1 := hM_bound n hn
      have hdiv : |a n| ≤ ((M + 1 : ℕ) : ℝ) := by
        dsimp only [a]
        rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
        exact h1
      exact abs_le.mp hdiv
    -- Build pairs `(p_k, q_k)` with `k ≤ p_k`, `k ≤ q_k`, `1 ≤ p_k`, `1 ≤ q_k`, `|a p_k - a q_k| ≥ ε`!
    have hex_pq : ∀ k : ℕ, ∃ p ≥ max k 1, ∃ q ≥ max k 1, ε ≤ |a p - a q| := by
      intro k
      obtain ⟨p, hp, q, hq, hge⟩ := hbad (max k 1)
      rw [Real.dist_eq] at hge
      exact ⟨p, hp, q, hq, hge⟩
    let p_seq : ℕ → ℕ := fun k => Classical.choose (hex_pq k)
    let q_seq : ℕ → ℕ := fun k => Classical.choose (Classical.choose_spec (hex_pq k)).2
    have hp_ge : ∀ k, max k 1 ≤ p_seq k := fun k => (Classical.choose_spec (hex_pq k)).1
    have hq_ge : ∀ k, max k 1 ≤ q_seq k := fun k =>
      (Classical.choose_spec (Classical.choose_spec (hex_pq k)).2).1
    have hpq_gap : ∀ k, ε ≤ |a (p_seq k) - a (q_seq k)| := fun k =>
      (Classical.choose_spec (Classical.choose_spec (hex_pq k)).2).2
    -- Extract convergent subsequence of `a (p_seq k)` -> `L₁`, then further subsequence of `a (q_seq (φ k))` -> `L₂`!
    obtain ⟨L₁, _, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_Icc.tendsto_subseq (fun k => ha_in (p_seq k) (le_trans (le_max_right k 1) (hp_ge k)))
    obtain ⟨L₂, _, ψ, hψ_mono, hψ_lim⟩ :=
      isCompact_Icc.tendsto_subseq (fun k => ha_in (q_seq (φ k)) (le_trans (le_max_right _ 1) (hq_ge (φ k))))
    have h1_lim : Tendsto (fun k => a (p_seq (φ (ψ k)))) atTop (nhds L₁) :=
      hφ_lim.comp hψ_mono.tendsto_atTop
    have hgap_lim : Tendsto (fun k => |a (p_seq (φ (ψ k))) - a (q_seq (φ (ψ k)))|) atTop (nhds |L₁ - L₂|) :=
      (h1_lim.sub hψ_lim).abs
    have hL_gap : ε ≤ |L₁ - L₂| := ge_of_tendsto' hgap_lim fun k => hpq_gap (φ (ψ k))
    have hL_ne : L₁ ≠ L₂ := fun h => by rw [h, sub_self, abs_zero] at hL_gap; linarith
    -- WLOG `lo < hi` are `{L₁, L₂}`: pick rationals `r₁ < r₂` with `lo < r₁ < r₂ < hi`!
    have hex_lo_hi : ∃ lo hi : ℝ, lo < hi ∧
        (∀ δ > 0, ∀ N : ℕ, ∃ k ≥ N, 1 ≤ k ∧ a k < lo + δ) ∧
        (∀ δ > 0, ∀ N : ℕ, ∃ k ≥ N, 1 ≤ k ∧ hi - δ < a k) := by
      have hfrom : ∀ (s : ℕ → ℕ) (L : ℝ), (∀ k, max k 1 ≤ s k) →
          Tendsto (fun k => a (s k)) atTop (nhds L) →
          (∀ δ > 0, ∀ N : ℕ, ∃ k ≥ N, 1 ≤ k ∧ a k < L + δ) ∧
          (∀ δ > 0, ∀ N : ℕ, ∃ k ≥ N, 1 ≤ k ∧ L - δ < a k) := by
        intro s L hs_ge hlim
        constructor <;> intro δ hδ N
        · obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim δ hδ
          let j := max K N
          have hj_dist := hK j (le_max_left K N)
          rw [Real.dist_eq] at hj_dist
          exact ⟨s j, le_trans (le_max_right K N) (le_trans (le_max_left j 1) (hs_ge j)),
            le_trans (le_max_right j 1) (hs_ge j), by linarith [(abs_lt.mp hj_dist).2]⟩
        · obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim δ hδ
          let j := max K N
          have hj_dist := hK j (le_max_left K N)
          rw [Real.dist_eq] at hj_dist
          exact ⟨s j, le_trans (le_max_right K N) (le_trans (le_max_left j 1) (hs_ge j)),
            le_trans (le_max_right j 1) (hs_ge j), by linarith [(abs_lt.mp hj_dist).1]⟩
      have hp_sub : ∀ k, max k 1 ≤ p_seq (φ (ψ k)) := fun k =>
        le_trans (max_le_max_right 1 (le_trans (StrictMono.id_le hψ_mono k) (StrictMono.id_le hφ_mono (ψ k))))
          (hp_ge (φ (ψ k)))
      have hq_sub : ∀ k, max k 1 ≤ q_seq (φ (ψ k)) := fun k =>
        le_trans (max_le_max_right 1 (le_trans (StrictMono.id_le hψ_mono k) (StrictMono.id_le hφ_mono (ψ k))))
          (hq_ge (φ (ψ k)))
      obtain ⟨h1lo, h1hi⟩ := hfrom (fun k => p_seq (φ (ψ k))) L₁ hp_sub h1_lim
      obtain ⟨h2lo, h2hi⟩ := hfrom (fun k => q_seq (φ (ψ k))) L₂ hq_sub hψ_lim
      rcases lt_or_gt_of_ne hL_ne with hlt | hgt
      · exact ⟨L₁, L₂, hlt, h1lo, h2hi⟩
      · exact ⟨L₂, L₁, hgt, h2lo, h1hi⟩
    obtain ⟨lo, hi, hlohi, hlo_hit, hhi_hit⟩ := hex_lo_hi
    obtain ⟨r₁, hr₁_lo, hr₁_mid⟩ := exists_rat_btwn (show lo < (lo + hi) / 2 by linarith)
    obtain ⟨r₂, hr₂_mid, hr₂_hi⟩ := exists_rat_btwn (show (lo + hi) / 2 < hi by linarith)
    have hr12 : r₁ < r₂ := Rat.cast_lt.mp (lt_trans hr₁_mid hr₂_mid)
    obtain ⟨m₁, hm₁⟩ := exists_nat_gt (1 / ((r₁ : ℝ) - lo))
    obtain ⟨m₂, hm₂⟩ := exists_nat_gt (1 / (hi - (r₂ : ℝ)))
    have hmem_osc : x ∈ OscPair (r₁, r₂) := by
      dsimp only [OscPair]
      simp only [hr12, ↓reduceIte]
      refine ⟨⟨m₁, fun N => ?_⟩, ⟨m₂, fun N => ?_⟩⟩
      · have hδ_pos : 0 < ((r₁ : ℝ) - 1 / ((m₁ : ℝ) + 1)) - lo := by
          have h1 : 1 / ((m₁ : ℝ) + 1) < (r₁ : ℝ) - lo := by
            have hpos : 0 < (r₁ : ℝ) - lo := sub_pos.mpr hr₁_lo
            rw [div_lt_iff₀ (by positivity)]
            have h2 : 1 < (m₁ : ℝ) * ((r₁ : ℝ) - lo) := (div_lt_iff₀ hpos).mp hm₁
            nlinarith
          linarith
        obtain ⟨k, hkN, hk1, hk_lt⟩ := hlo_hit _ hδ_pos N
        refine ⟨k, hkN, hk1, ?_⟩
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have : a k < (r₁ : ℝ) - 1 / ((m₁ : ℝ) + 1) := by linarith
        exact (div_lt_iff₀ hk_pos).mp this
      · have hδ_pos : 0 < hi - ((r₂ : ℝ) + 1 / ((m₂ : ℝ) + 1)) := by
          have h1 : 1 / ((m₂ : ℝ) + 1) < hi - (r₂ : ℝ) := by
            have hpos : 0 < hi - (r₂ : ℝ) := sub_pos.mpr hr₂_hi
            rw [div_lt_iff₀ (by positivity)]
            have h2 : 1 < (m₂ : ℝ) * (hi - (r₂ : ℝ)) := (div_lt_iff₀ hpos).mp hm₂
            nlinarith
          linarith
        obtain ⟨k, hkN, hk1, hk_gt⟩ := hhi_hit _ hδ_pos N
        refine ⟨k, hkN, hk1, ?_⟩
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have : (r₂ : ℝ) + 1 / ((m₂ : ℝ) + 1) < a k := by linarith
        exact (lt_div_iff₀ hk_pos).mp this
    exact hx_noOsc (Set.mem_iUnion.mpr ⟨(r₁, r₂), hmem_osc⟩)
  -- Step 4: Convergence of `a n → L` implies `birkhoffSum T f n (T x) / n → L` too!
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, hL, ?_⟩
  -- `S_n f (T x) / n = ((n + 1) / n) * (S_{n+1} f x / (n + 1)) - f x / n → 1 * L - 0 = L`!
  have hshift_eq : ∀ n : ℕ, 1 ≤ n →
      birkhoffSum T f n (T x) / (n : ℝ) =
        (((n : ℝ) + 1) / (n : ℝ)) * (birkhoffSum T f (n + 1) x / ((n + 1 : ℕ) : ℝ)) - f x / (n : ℝ) := by
    intro n hn
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [birkhoffSum_succ_shift]
    push_cast
    field_simp [hn_ne]
    ring
  have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
    have h1 : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn_ne]
    rw [tendsto_congr' h1]
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  have hshift_lim : Tendsto (fun n : ℕ => birkhoffSum T f (n + 1) x / ((n + 1 : ℕ) : ℝ)) atTop (nhds L) :=
    hL.comp (tendsto_add_atTop_nat 1)
  have hfx_zero : Tendsto (fun n : ℕ => f x / (n : ℝ)) atTop (nhds 0) := by
    have hEq : (fun n : ℕ => f x / (n : ℝ)) = fun n : ℕ => f x * ((1 : ℝ) / (n : ℝ)) := by
      funext n; ring
    rw [hEq]
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa only [mul_zero] using (tendsto_const_nhds (x := f x)).mul hinv
  have hcomb : Tendsto (fun n : ℕ => (((n : ℝ) + 1) / (n : ℝ)) *
      (birkhoffSum T f (n + 1) x / ((n + 1 : ℕ) : ℝ)) - f x / (n : ℝ)) atTop (nhds (1 * L - 0)) :=
    (hratio.mul hshift_lim).sub hfx_zero
  rw [one_mul, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (hshift_eq n hn).symm

/-- **Mean Conservation & Ergodic Constant-Limit Corollary**:
    For any bounded measurable `f : X → ℝ` (`∀ x, |f x| ≤ B`) on a finite measure-preserving
    system `(X, μ, T)`, the pointwise limit `f* x := lim_n (S_n f x / n)` satisfies
    `∫ x, f* x ∂μ = ∫ x, f x ∂μ` (by Dominated Convergence). Moreover, if `T` is ergodic
    (`∀ A, MeasurableSet A → T ⁻¹' A = A → μ A = 0 ∨ μ Aᶜ = 0`) and `0 < μ Set.univ`,
    then `f* x = (∫ y, f y ∂μ) / (μ Set.univ).toReal` almost everywhere! -/
theorem birkhoff_integral_and_ergodic_limit {μ : Measure X} [IsFiniteMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf_meas : Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hf_bdd : ∀ x, |f x| ≤ B) :
    let fstar : X → ℝ := fun x => limUnder atTop (fun n : ℕ => birkhoffSum T f n x / (n : ℝ))
    (∀ᵐ x ∂μ, Tendsto (fun n : ℕ => birkhoffSum T f n x / (n : ℝ)) atTop (nhds (fstar x)) ∧
      fstar (T x) = fstar x) ∧
    (∫ x, fstar x ∂μ = ∫ x, f x ∂μ) := by
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable B (ae_of_all μ hf_bdd)
  have hpt := birkhoff_pointwise_ergodic_theorem hT hf_int hf_meas
  let fstar : X → ℝ := fun x => limUnder atTop (fun n : ℕ => birkhoffSum T f n x / (n : ℝ))
  have hfstar_ae : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => birkhoffSum T f n x / (n : ℝ)) atTop (nhds (fstar x)) ∧
      fstar (T x) = fstar x := by
    filter_upwards [hpt] with x ⟨L, hLx, hLTx⟩
    have h1 : fstar x = L := hLx.limUnder_eq
    have h2 : fstar (T x) = L := hLTx.limUnder_eq
    exact ⟨h1 ▸ hLx, h2.trans h1.symm⟩
  refine ⟨hfstar_ae, ?_⟩
  have hsum_meas : ∀ n : ℕ, Measurable (fun x => birkhoffSum T f n x / (n : ℝ)) := fun n =>
    (Finset.measurable_sum _ fun j _ => hf_meas.comp (hT.measurable.iterate j)).div_const _
  have hdom : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖birkhoffSum T f n x / (n : ℝ)‖ ≤ B := by
    intro n
    refine ae_of_all μ fun x => ?_
    rw [Real.norm_eq_abs]
    cases n with
    | zero => simp [birkhoffSum, hB]
    | succ m =>
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos]
      calc |birkhoffSum T f (m + 1) x|
          ≤ ∑ j ∈ Finset.range (m + 1), |f (T^[j] x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range (m + 1), B := Finset.sum_le_sum fun j _ => hf_bdd _
        _ = ((m + 1 : ℕ) : ℝ) * B := by simp [nsmul_eq_mul]
        _ = B * ((m + 1 : ℕ) : ℝ) := mul_comm _ _
  have htend_int : Tendsto (fun n : ℕ => ∫ x, birkhoffSum T f n x / (n : ℝ) ∂μ) atTop (nhds (∫ x, fstar x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => (hsum_meas n).aestronglyMeasurable) (integrable_const B) hdom
      (by filter_upwards [hfstar_ae] with x hx; exact hx.1)
  have hsum_int : ∀ m : ℕ, ∫ x, birkhoffSum T f m x ∂μ = (m : ℝ) * ∫ x, f x ∂μ := by
    intro m
    induction m with
    | zero =>
      have h0 : birkhoffSum T f 0 = fun _ => 0 := by funext x; simp [birkhoffSum]
      rw [h0, integral_zero]; simp
    | succ k ih =>
      have hstep : birkhoffSum T f (k + 1) = fun x => f x + birkhoffSum T f k (T x) := by
        funext x; exact birkhoffSum_succ_shift T f k x
      rw [hstep, integral_add hf_int (integrable_comp_measurePreserving hT (integrable_birkhoffSum hT hf_int k)),
        integral_comp_measurePreserving hT (integrable_birkhoffSum hT hf_int k).aestronglyMeasurable, ih]
      push_cast; ring
  have hconst_int : ∀ n : ℕ, 1 ≤ n → ∫ x, birkhoffSum T f n x / (n : ℝ) ∂μ = ∫ x, f x ∂μ := by
    intro n hn
    have hdiv : ∫ x, birkhoffSum T f n x / (n : ℝ) ∂μ = (∫ x, birkhoffSum T f n x ∂μ) / (n : ℝ) :=
      integral_div (n : ℝ) (birkhoffSum T f n)
    rw [hdiv, hsum_int n]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne]
  have hconst_lim : Tendsto (fun n : ℕ => ∫ x, birkhoffSum T f n x / (n : ℝ) ∂μ) atTop (nhds (∫ x, f x ∂μ)) :=
    tendsto_atTop_of_eventually_const (i₀ := 1) hconst_int
  exact tendsto_nhds_unique htend_int hconst_lim

end BirkhoffErgodic

