import Mathlib

/-!
# Doob's Martingale Convergence Theory (1953)

A 100%-from-scratch Lean 4 + Mathlib formalization on an arbitrary probability space
`(Ω, m₀, μ)` with an arbitrary discrete-time filtration `ℱ : ℕ → MeasurableSpace Ω`,
without invoking Mathlib's `Submartingale`, `Martingale`, `upcrossings`, or `condExp`:

1. **Filtration, Submartingale, Martingale & Stopping-Time API**: Self-contained
   integral-over-`ℱ n`-event definition of `IsSubmartingale` and `IsMartingale`,
   convex transform `max (X n - a) 0` preserving submartingality, and bounded
   stopping-time decomposition.
2. **Doob's Optional Stopping Theorem (1953)**: For ANY stopping times `σ ≤ τ ≤ N`,
   `∫ ω, X (σ ω) ω ∂μ ≤ ∫ ω, X (τ ω) ω ∂μ` (with equality for martingales), plus
   the classic single-stopping-time form `∫ X 0 ≤ ∫ X τ ≤ ∫ X N`.
3. **Doob's Maximal `L¹` Inequality (1953)**: For any nonnegative submartingale `X`,
   horizon `N`, and `λ > 0`,
   `λ * (μ {ω | ∃ k ≤ N, λ ≤ X k ω}).toReal ≤ ∫ ω in {ω | ∃ k ≤ N, λ ≤ X k ω}, X N ω ∂μ ≤ ∫ ω, X N ω ∂μ`.
4. **Doob's Upcrossing Inequality (1953)**: Explicit predictable `{0, 1}`-trading
   strategy counting exact completed upcrossings `U_N(a, b, ω)` of `[a, b]` (`a < b`),
   proving `(b - a) * ∫ ω, (U_N a b ω : ℝ) ∂μ ≤ ∫ ω, max (X N ω - a) 0 ∂μ - ∫ ω, max (X 0 ω - a) 0 ∂μ`.
5. **Doob's Almost-Sure Martingale Convergence Theorem (1953)**: Every `L¹`-bounded
   submartingale (`∀ n, ∫ ω, max (X n ω) 0 ∂μ ≤ M`) converges almost surely to a
   finite real limit (`∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun n => X n ω) atTop (nhds L)`).
-/

open MeasureTheory Filter Topology

namespace DoobMartingaleConvergence

variable {Ω : Type*}

/-! ## Section 1: Filtrations, Submartingales, Martingales & Stopping Times -/

/-- A discrete-time filtration on `(Ω, m₀)`: an increasing sequence of sub-σ-algebras. -/
structure IsFiltration [m₀ : MeasurableSpace Ω] (ℱ : ℕ → MeasurableSpace Ω) : Prop where
  le_ambient : ∀ n, ℱ n ≤ m₀
  mono : Monotone ℱ

/-- Integral-characterized submartingale on `(Ω, m₀, μ)` with respect to `ℱ`:
    adapted, integrable, and `∫_A X_n ≤ ∫_A X_{n+1}` for every `ℱ_n`-measurable event `A`. -/
structure IsSubmartingale [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → ℝ) : Prop where
  filt : IsFiltration ℱ
  adapted : ∀ n, Measurable[ℱ n] (X n)
  integrable : ∀ n, Integrable (X n) μ
  submart : ∀ n (A : Set Ω), MeasurableSet[ℱ n] A →
    ∫ ω in A, X n ω ∂μ ≤ ∫ ω in A, X (n + 1) ω ∂μ

/-- A martingale is a process `X` such that both `X` and `-X` are submartingales
    (equivalently `∫_A X_n = ∫_A X_{n+1}` for every `A ∈ ℱ_n`). -/
structure IsMartingale [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → ℝ) : Prop where
  filt : IsFiltration ℱ
  adapted : ∀ n, Measurable[ℱ n] (X n)
  integrable : ∀ n, Integrable (X n) μ
  mart : ∀ n (A : Set Ω), MeasurableSet[ℱ n] A →
    ∫ ω in A, X n ω ∂μ = ∫ ω in A, X (n + 1) ω ∂μ

/-- A discrete stopping time `τ : Ω → ℕ` relative to `ℱ`: `{τ = n} ∈ ℱ_n` for every `n`. -/
def IsStoppingTime (ℱ : ℕ → MeasurableSpace Ω) (τ : Ω → ℕ) : Prop :=
  ∀ n : ℕ, MeasurableSet[ℱ n] {ω | τ ω = n}

namespace IsMartingale

lemma toSubmartingale [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (h : IsMartingale μ ℱ X) :
    IsSubmartingale μ ℱ X :=
  ⟨h.filt, h.adapted, h.integrable, fun n A hA => le_of_eq (h.mart n A hA)⟩

lemma neg_toSubmartingale [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (h : IsMartingale μ ℱ X) :
    IsSubmartingale μ ℱ (fun n ω => -X n ω) :=
  ⟨h.filt, fun n => (h.adapted n).neg, fun n => (h.integrable n).neg, fun n A hA => by
    simp only [integral_neg, h.mart n A hA, le_refl]⟩

end IsMartingale

lemma IsSubmartingale.submart_le [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (hX : IsSubmartingale μ ℱ X)
    {m n : ℕ} (hmn : m ≤ n) {A : Set Ω} (hA : MeasurableSet[ℱ m] A) :
    ∫ ω in A, X m ω ∂μ ≤ ∫ ω in A, X n ω ∂μ := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    exact le_trans ih (hX.submart k A (hX.filt.mono hmk A hA))

/-- Truncating a submartingale at any constant `a : ℝ` (`Y n ω = max (X n ω - a) 0`)
    yields a nonnegative submartingale. -/
lemma IsSubmartingale.pos_sub [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (hX : IsSubmartingale μ ℱ X) (a : ℝ) :
    IsSubmartingale μ ℱ (fun n ω => max (X n ω - a) 0) := by
  have hY_meas : ∀ n, Measurable[ℱ n] (fun ω => max (X n ω - a) 0) := fun n =>
    ((hX.adapted n).sub measurable_const).max measurable_const
  have hY_int : ∀ n, Integrable (fun ω => max (X n ω - a) 0) μ := fun n =>
    ((hX.integrable n).sub (integrable_const a)).sup (integrable_const 0)
  refine ⟨hX.filt, hY_meas, hY_int, fun n A hA => ?_⟩
  let Apos : Set Ω := A ∩ {ω | a ≤ X n ω}
  let Aneg : Set Ω := A ∩ {ω | X n ω < a}
  have hpos_F : MeasurableSet[ℱ n] Apos :=
    hA.inter ((hX.adapted n) measurableSet_Ici)
  have hneg_F : MeasurableSet[ℱ n] Aneg :=
    hA.inter ((hX.adapted n) measurableSet_Iio)
  have hpos_m : MeasurableSet[m₀] Apos := hX.filt.le_ambient n _ hpos_F
  have hneg_m : MeasurableSet[m₀] Aneg := hX.filt.le_ambient n _ hneg_F
  have hunion : Apos ∪ Aneg = A := by
    ext ω; simp only [Set.mem_union, Apos, Aneg, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases le_or_gt a (X n ω) with hle | hlt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hlt⟩
  have hdisj : Disjoint Apos Aneg := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Apos, Aneg, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
    exact not_lt_of_ge h1.2 h2.2
  rw [← hunion, setIntegral_union hdisj hneg_m (hY_int n).integrableOn (hY_int n).integrableOn,
      setIntegral_union hdisj hneg_m (hY_int (n + 1)).integrableOn (hY_int (n + 1)).integrableOn]
  refine add_le_add ?_ ?_
  · -- On `Apos = A ∩ {a ≤ X n}`: `max (X n - a) 0 = X n - a`, and `X (n+1) - a ≤ max (X (n+1) - a) 0`!
    have heq_pos : ∫ ω in Apos, max (X n ω - a) 0 ∂μ = ∫ ω in Apos, (X n ω - a) ∂μ := by
      refine setIntegral_congr_fun hpos_m fun ω hω => ?_
      exact max_eq_left (sub_nonneg.mpr hω.2)
    have hsub_int : ∫ ω in Apos, (X n ω - a) ∂μ ≤ ∫ ω in Apos, (X (n + 1) ω - a) ∂μ := by
      rw [integral_sub (hX.integrable n).integrableOn (integrableOn_const (measure_ne_top μ Apos)),
          integral_sub (hX.integrable (n + 1)).integrableOn (integrableOn_const (measure_ne_top μ Apos))]
      linarith [hX.submart n Apos hpos_F]
    have hle_max : ∫ ω in Apos, (X (n + 1) ω - a) ∂μ ≤ ∫ ω in Apos, max (X (n + 1) ω - a) 0 ∂μ :=
      setIntegral_mono_on ((hX.integrable (n + 1)).sub (integrable_const a)).integrableOn
        (hY_int (n + 1)).integrableOn hpos_m fun ω _ => le_max_left _ _
    exact le_trans (le_of_eq heq_pos) (le_trans hsub_int hle_max)
  · -- On `Aneg = A ∩ {X n < a}`: `max (X n - a) 0 = 0 ≤ max (X (n+1) - a) 0`!
    have heq_neg : ∫ ω in Aneg, max (X n ω - a) 0 ∂μ = 0 := by
      have h0 : ∫ ω in Aneg, max (X n ω - a) 0 ∂μ = ∫ _ in Aneg, (0 : ℝ) ∂μ :=
        setIntegral_congr_fun hneg_m fun ω hω => max_eq_right (le_of_lt (sub_neg.mpr hω.2))
      rw [h0, integral_zero]
    rw [heq_neg]
    exact setIntegral_nonneg hneg_m fun _ _ => le_max_right _ _

/-- Helper: finite-sum integrability and linearity over a `Finset`. -/
private lemma integrable_finset_sum' [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [h1, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-! ## Section 2: Doob's Optional Stopping Theorem & Maximal `L¹` Inequality (1953) -/

/-- Auxiliary: if `τ ≤ N` is a stopping time, `X (τ ω) ω` is integrable and its integral
    splits over `{τ = k}` for `k ∈ Finset.range (N + 1)`. -/
lemma stopped_integrable_and_sum [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (hX : IsSubmartingale μ ℱ X)
    {τ : Ω → ℕ} (hτ : IsStoppingTime ℱ τ) {N : ℕ} (hτN : ∀ ω, τ ω ≤ N) :
    Integrable (fun ω => X (τ ω) ω) μ ∧
    ∫ ω, X (τ ω) ω ∂μ = ∑ k ∈ Finset.range (N + 1), ∫ ω in {ω | τ ω = k}, X k ω ∂μ := by
  have heq : (fun ω => X (τ ω) ω) =
      fun ω => ∑ k ∈ Finset.range (N + 1), ({ω | τ ω = k}).indicator (X k) ω := by
    funext ω
    rw [Finset.sum_eq_single (τ ω)]
    · exact (Set.indicator_of_mem rfl (X (τ ω))).symm
    · intro k _ hk; exact Set.indicator_of_notMem (fun h => hk (Eq.symm h)) (X k)
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (hτN ω)))).elim
  have hind_int : ∀ k ∈ Finset.range (N + 1),
      Integrable (({ω | τ ω = k}).indicator (X k)) μ := fun k _ =>
    (hX.integrable k).indicator (hX.filt.le_ambient k _ (hτ k))
  rw [heq]
  refine ⟨integrable_finset_sum' _ hind_int, ?_⟩
  rw [integral_finset_sum' _ hind_int]
  refine Finset.sum_congr rfl fun k _ => integral_indicator (hX.filt.le_ambient k _ (hτ k))

/-- **Doob's Optional Stopping Theorem (Two Bounded Stopping Times, 1953)**:
    For any submartingale `X` and bounded stopping times `σ ≤ τ ≤ N`,
    `∫ ω, X (σ ω) ω ∂μ ≤ ∫ ω, X (τ ω) ω ∂μ`. -/
theorem doob_optional_stopping_submartingale [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (hX : IsSubmartingale μ ℱ X)
    {σ τ : Ω → ℕ} (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    {N : ℕ} (hστ : ∀ ω, σ ω ≤ τ ω) (hτN : ∀ ω, τ ω ≤ N) :
    ∫ ω, X (σ ω) ω ∂μ ≤ ∫ ω, X (τ ω) ω ∂μ := by
  -- Express `X (τ ω) ω - X (σ ω) ω = ∑_{k < N} 1_{σ ≤ k < τ} (X (k+1) - X k)`!
  have hσN : ∀ ω, σ ω ≤ N := fun ω => le_trans (hστ ω) (hτN ω)
  have hσ_int := (stopped_integrable_and_sum hX hσ hσN).1
  have hτ_int := (stopped_integrable_and_sum hX hτ hτN).1
  let A : ℕ → Set Ω := fun k => {ω | σ ω ≤ k ∧ k < τ ω}
  have hA_F : ∀ k, MeasurableSet[ℱ k] (A k) := by
    intro k
    have h1 : {ω | σ ω ≤ k} = ⋃ j ∈ Finset.range (k + 1), {ω | σ ω = j} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
      exact ⟨fun h => ⟨σ ω, by omega, rfl⟩, by rintro ⟨j, hj, rfl⟩; omega⟩
    have h2 : {ω | k < τ ω} = (⋃ j ∈ Finset.range (k + 1), {ω | τ ω = j})ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_range]
      exact ⟨fun h ⟨j, hj, hτj⟩ => by omega, fun h => by by_contra hle; exact h ⟨τ ω, by omega, rfl⟩⟩
    have hm1 : MeasurableSet[ℱ k] {ω | σ ω ≤ k} := by
      rw [h1]
      exact Finset.measurableSet_biUnion _ fun j hj =>
        hX.filt.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) _ (hσ j)
    have hm2 : MeasurableSet[ℱ k] {ω | k < τ ω} := by
      rw [h2]
      exact (Finset.measurableSet_biUnion _ fun j hj =>
        hX.filt.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) _ (hτ j)).compl
    exact hm1.inter hm2
  have htele : ∀ ω, X (τ ω) ω - X (σ ω) ω =
      ∑ k ∈ Finset.range N, (A k).indicator (fun ω => X (k + 1) ω - X k ω) ω := by
    intro ω
    have hsum_range : ∀ a b : ℕ, a ≤ b → b ≤ N →
        X b ω - X a ω = ∑ k ∈ Finset.range N,
          if a ≤ k ∧ k < b then X (k + 1) ω - X k ω else 0 := by
      intro a b hab hbN
      induction b with
      | zero =>
        have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
        subst ha0; simp
      | succ m ih =>
        by_cases hlt : a ≤ m
        · have ih' := ih hlt (Nat.le_of_succ_le hbN)
          have hstep : (∑ k ∈ Finset.range N, if a ≤ k ∧ k < m + 1 then X (k + 1) ω - X k ω else 0) =
              (∑ k ∈ Finset.range N, if a ≤ k ∧ k < m then X (k + 1) ω - X k ω else 0) +
              (X (m + 1) ω - X m ω) := by
            have hadd : (∑ k ∈ Finset.range N, if a ≤ k ∧ k < m + 1 then X (k + 1) ω - X k ω else 0) -
                (∑ k ∈ Finset.range N, if a ≤ k ∧ k < m then X (k + 1) ω - X k ω else 0) =
                X (m + 1) ω - X m ω := by
              rw [← Finset.sum_sub_distrib, Finset.sum_eq_single m]
              · simp only [hlt, Nat.lt_succ_self, and_self, ↓reduceIte, lt_irrefl, and_false, sub_zero]
              · intro k _ hkm
                by_cases hk : a ≤ k ∧ k < m
                · have hk' : a ≤ k ∧ k < m + 1 := ⟨hk.1, Nat.lt_succ_of_lt hk.2⟩
                  simp only [hk, hk', ↓reduceIte, sub_self]
                · have hk' : ¬ (a ≤ k ∧ k < m + 1) := by omega
                  simp only [hk, hk', sub_self]
              · intro hnot; exact (hnot (Finset.mem_range.mpr hbN)).elim
            linarith
          linarith
        · have ham : a = m + 1 := by omega
          subst ham
          simp only [sub_self]
          symm
          refine Finset.sum_eq_zero fun k _ => ?_
          have hno : ¬ (m + 1 ≤ k ∧ k < m + 1) := by omega
          simp only [hno, ↓reduceIte]
    have h := hsum_range (σ ω) (τ ω) (hστ ω) (hτN ω)
    rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : ω ∈ A k
    · rw [Set.indicator_of_mem hk]; simp only [A, Set.mem_ofPred_eq] at hk
      simp only [hk.1, hk.2, and_self, ↓reduceIte]
    · rw [Set.indicator_of_notMem hk]; simp only [A, Set.mem_ofPred_eq] at hk
      simp only [hk, ↓reduceIte]
  have hind_int : ∀ k ∈ Finset.range N,
      Integrable ((A k).indicator (fun ω => X (k + 1) ω - X k ω)) μ := fun k _ =>
    ((hX.integrable (k + 1)).sub (hX.integrable k)).indicator (hX.filt.le_ambient k _ (hA_F k))
  have hdiff_nn : 0 ≤ ∫ ω, (X (τ ω) ω - X (σ ω) ω) ∂μ := by
    have hfn : (fun ω => X (τ ω) ω - X (σ ω) ω) =
        fun ω => ∑ k ∈ Finset.range N, (A k).indicator (fun ω => X (k + 1) ω - X k ω) ω :=
      funext htele
    rw [hfn, integral_finset_sum' _ hind_int]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [integral_indicator (hX.filt.le_ambient k _ (hA_F k)),
        integral_sub (hX.integrable (k + 1)).integrableOn (hX.integrable k).integrableOn]
    linarith [hX.submart k (A k) (hA_F k)]
  rw [integral_sub hτ_int hσ_int] at hdiff_nn
  linarith

/-- **Doob's Optional Stopping Theorem for Martingales**: exact equality `∫ X_σ = ∫ X_τ`. -/
theorem doob_optional_stopping_martingale [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (hX : IsMartingale μ ℱ X)
    {σ τ : Ω → ℕ} (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    {N : ℕ} (hστ : ∀ ω, σ ω ≤ τ ω) (hτN : ∀ ω, τ ω ≤ N) :
    ∫ ω, X (σ ω) ω ∂μ = ∫ ω, X (τ ω) ω ∂μ := by
  have hle := doob_optional_stopping_submartingale hX.toSubmartingale hσ hτ hστ hτN
  have hge := doob_optional_stopping_submartingale hX.neg_toSubmartingale hσ hτ hστ hτN
  simp only [integral_neg] at hge
  linarith

/-- **Doob's Maximal `L¹` Inequality (1953)** (proved 100% from scratch):
    For any nonnegative submartingale `X`, horizon `N`, and `c > 0`,
    `c * (μ {ω | ∃ k ≤ N, c ≤ X k ω}).toReal ≤ ∫ ω in {ω | ∃ k ≤ N, c ≤ X k ω}, X N ω ∂μ ≤ ∫ ω, X N ω ∂μ`. -/
theorem doob_maximal_inequality [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (hX : IsSubmartingale μ ℱ X)
    (hnn : ∀ n ω, 0 ≤ X n ω) (N : ℕ) {c : ℝ} (hc : 0 < c) :
    let E := {ω | ∃ k ≤ N, c ≤ X k ω}
    c * (μ E).toReal ≤ ∫ ω in E, X N ω ∂μ ∧ ∫ ω in E, X N ω ∂μ ≤ ∫ ω, X N ω ∂μ := by
  classical
  let E : Set Ω := {ω | ∃ k ≤ N, c ≤ X k ω}
  -- Partition `E` into first-hitting sets `E_k = {∀ j < k, X j < c} ∩ {c ≤ X k}` for `k ≤ N`!
  let Ek : ℕ → Set Ω := fun k => (⋂ j ∈ Finset.range k, {ω | X j ω < c}) ∩ {ω | c ≤ X k ω}
  have hEk_F : ∀ k, MeasurableSet[ℱ k] (Ek k) := fun k =>
    (Finset.measurableSet_biInter _ fun j hj =>
      hX.filt.mono (le_of_lt (Finset.mem_range.mp hj)) _ ((hX.adapted j) measurableSet_Iio)).inter
      ((hX.adapted k) measurableSet_Ici)
  have hEk_m : ∀ k, MeasurableSet[m₀] (Ek k) := fun k => hX.filt.le_ambient k _ (hEk_F k)
  have hEk_disj : Set.PairwiseDisjoint (↑(Finset.range (N + 1)) : Set ℕ) Ek := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω hωi hωj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have h1 : X i ω < c := Set.mem_iInter₂.mp hωj.1 i (Finset.mem_range.mpr hlt)
      have h2 : c ≤ X i ω := hωi.2
      exact not_lt_of_ge h2 h1
    · have h1 : X j ω < c := Set.mem_iInter₂.mp hωi.1 j (Finset.mem_range.mpr hlt)
      have h2 : c ≤ X j ω := hωj.2
      exact not_lt_of_ge h2 h1
  have hE_eq : (⋃ k ∈ Finset.range (N + 1), Ek k) = E := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_range, E, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk, _, hge⟩; exact ⟨k, Nat.le_of_lt_succ hk, hge⟩
    · rintro ⟨k, hkN, hge⟩
      have hex : ∃ m, c ≤ X m ω := ⟨k, hge⟩
      let k₀ := Nat.find hex
      have hk₀_le : k₀ ≤ k := Nat.find_min' hex hge
      refine ⟨k₀, Nat.lt_succ_of_le (le_trans hk₀_le hkN), ?_, Nat.find_spec hex⟩
      refine Set.mem_iInter₂.mpr fun j hj => ?_
      have hj_lt : j < k₀ := Finset.mem_range.mp hj
      exact lt_of_not_ge (Nat.find_min hex hj_lt)
  have hE_m : MeasurableSet[m₀] E := by
    rw [← hE_eq]; exact Finset.measurableSet_biUnion _ fun k _ => hEk_m k
  have hpart1 : c * (μ E).toReal ≤ ∫ ω in E, X N ω ∂μ := by
    have hμE : μ E = ∑ k ∈ Finset.range (N + 1), μ (Ek k) := by
      rw [← hE_eq, measure_biUnion_finset hEk_disj fun k _ => hEk_m k]
    have hμE_real : (μ E).toReal = ∑ k ∈ Finset.range (N + 1), (μ (Ek k)).toReal := by
      rw [hμE, ENNReal.toReal_sum fun k _ => measure_ne_top μ (Ek k)]
    have hint_E : ∫ ω in E, X N ω ∂μ = ∑ k ∈ Finset.range (N + 1), ∫ ω in Ek k, X N ω ∂μ := by
      rw [← hE_eq, integral_biUnion_finset _ (fun k _ => hEk_m k) hEk_disj
        fun k _ => (hX.integrable N).integrableOn]
    rw [hμE_real, hint_E, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    calc c * (μ (Ek k)).toReal
        = ∫ _ in Ek k, c ∂μ := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      _ ≤ ∫ ω in Ek k, X k ω ∂μ := setIntegral_mono_on (integrableOn_const (measure_ne_top μ (Ek k)))
            (hX.integrable k).integrableOn (hEk_m k) fun ω hω => hω.2
      _ ≤ ∫ ω in Ek k, X N ω ∂μ := hX.submart_le hkN (hEk_F k)
  have hpart2 : ∫ ω in E, X N ω ∂μ ≤ ∫ ω, X N ω ∂μ :=
    setIntegral_le_integral (hX.integrable N) (ae_of_all _ fun ω => hnn N ω)
  exact ⟨hpart1, hpart2⟩

/-! ## Section 3: Doob's Upcrossing Inequality (1953) -/

/-- Predictable `{0, 1}` holding state for upcrossings of `[a, b]`:
    buy whenever `X k ≤ a`; hold until `b ≤ X (k + 1)`, at which point sell. -/
noncomputable def holdState (X : ℕ → Ω → ℝ) (a b : ℝ) : ℕ → Ω → Bool
  | 0, ω => decide (X 0 ω ≤ a)
  | k + 1, ω => if holdState X a b k ω then decide (X (k + 1) ω < b) else decide (X (k + 1) ω ≤ a)

/-- Exact count of completed upcrossings of `[a, b]` by `(X 0 ω, ..., X N ω)`. -/
noncomputable def upcrossings (X : ℕ → Ω → ℝ) (a b : ℝ) : ℕ → Ω → ℕ
  | 0, _ => 0
  | k + 1, ω => upcrossings X a b k ω + if holdState X a b k ω ∧ b ≤ X (k + 1) ω then 1 else 0

/-- Cumulative trading gain of the predictable strategy on `Y k ω = max (X k ω - a) 0`. -/
noncomputable def tradingGain (X : ℕ → Ω → ℝ) (a b : ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | k + 1, ω => tradingGain X a b k ω +
      if holdState X a b k ω then (max (X (k + 1) ω - a) 0 - max (X k ω - a) 0) else 0

lemma upcrossings_mono (X : ℕ → Ω → ℝ) (a b : ℝ) (ω : Ω) :
    Monotone (fun N => upcrossings X a b N ω) :=
  monotone_nat_of_le_succ fun _k => Nat.le_add_right _ _

lemma holdState_measurable [m₀ : MeasurableSpace Ω] {ℱ : ℕ → MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} (hfilt : IsFiltration ℱ) (hadapt : ∀ n, Measurable[ℱ n] (X n))
    (a b : ℝ) (k : ℕ) : MeasurableSet[ℱ k] {ω | holdState X a b k ω = true} := by
  induction k with
  | zero =>
    have heq : {ω | holdState X a b 0 ω = true} = {ω | X 0 ω ≤ a} := by
      ext ω; simp [holdState]
    rw [heq]; exact (hadapt 0) measurableSet_Iic
  | succ k ih =>
    have heq : {ω | holdState X a b (k + 1) ω = true} =
        ({ω | holdState X a b k ω = true} ∩ {ω | X (k + 1) ω < b}) ∪
        ({ω | holdState X a b k ω = true}ᶜ ∩ {ω | X (k + 1) ω ≤ a}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, holdState, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      cases h : holdState X a b k ω <;> simp
    rw [heq]
    have ih' : MeasurableSet[ℱ (k + 1)] {ω | holdState X a b k ω = true} :=
      hfilt.mono (Nat.le_succ k) _ ih
    exact (ih'.inter ((hadapt (k + 1)) measurableSet_Iio)).union
      (ih'.compl.inter ((hadapt (k + 1)) measurableSet_Iic))

lemma upcrossings_measurable [m₀ : MeasurableSpace Ω] {ℱ : ℕ → MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} (hfilt : IsFiltration ℱ) (hadapt : ∀ n, Measurable[ℱ n] (X n))
    (a b : ℝ) (N : ℕ) : Measurable[m₀] (fun ω => (upcrossings X a b N ω : ℝ)) := by
  induction N with
  | zero => simp [upcrossings]
  | succ k ih =>
    have heq : (fun ω => (upcrossings X a b (k + 1) ω : ℝ)) =
        fun ω => (upcrossings X a b k ω : ℝ) +
          ({ω | holdState X a b k ω = true} ∩ {ω | b ≤ X (k + 1) ω}).indicator (fun _ => (1 : ℝ)) ω := by
      funext ω
      simp only [upcrossings, Nat.cast_add]
      congr 1
      by_cases h : holdState X a b k ω = true ∧ b ≤ X (k + 1) ω
      · have hmem : ω ∈ {ω | holdState X a b k ω = true} ∩ {ω | b ≤ X (k + 1) ω} := h
        rw [Set.indicator_of_mem hmem]; simp [h]
      · have hnot : ω ∉ {ω | holdState X a b k ω = true} ∩ {ω | b ≤ X (k + 1) ω} := h
        rw [Set.indicator_of_notMem hnot]; simp [h]
    rw [heq]
    have hset_m : MeasurableSet[m₀] ({ω | holdState X a b k ω = true} ∩ {ω | b ≤ X (k + 1) ω}) :=
      (hfilt.le_ambient k _ (holdState_measurable hfilt hadapt a b k)).inter
        (hfilt.le_ambient (k + 1) _ ((hadapt (k + 1)) measurableSet_Ici))
    exact ih.add (measurable_const.indicator hset_m)

lemma upcrossings_le (X : ℕ → Ω → ℝ) (a b : ℝ) (N : ℕ) (ω : Ω) :
    upcrossings X a b N ω ≤ N := by
  induction N with
  | zero => simp [upcrossings]
  | succ k ih =>
    dsimp only [upcrossings]
    split_ifs <;> omega

/-- Core pointwise trading invariant: for every `N : ℕ` and `ω : Ω`,
    `(b - a) * U_N(ω) + (if H_N(ω) then max (X_N(ω) - a) 0 else 0) ≤ G_N(ω)`. -/
lemma upcrossings_pointwise_gain (X : ℕ → Ω → ℝ) {a b : ℝ} (_hab : a < b) (N : ℕ) (ω : Ω) :
    (b - a) * (upcrossings X a b N ω : ℝ) +
      (if holdState X a b N ω then max (X N ω - a) 0 else 0) ≤
    tradingGain X a b N ω := by
  induction N with
  | zero =>
    simp only [upcrossings, Nat.cast_zero, mul_zero, zero_add, tradingGain, holdState]
    by_cases h0 : X 0 ω ≤ a
    · simp only [h0, decide_true, ↓reduceIte, max_eq_right (sub_nonpos.mpr h0), le_refl]
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, le_refl]
  | succ k ih =>
    simp only [upcrossings, tradingGain, holdState]
    by_cases hk : holdState X a b k ω = true
    · -- Holding at step `k`: `G (k+1) = G k + (Y (k+1) - Y k)`!
      simp only [hk, ↓reduceIte, true_and] at ih ⊢
      by_cases hge : b ≤ X (k + 1) ω
      · -- Sell! Upcrossing completed!
        have hnotlt : ¬ (X (k + 1) ω < b) := not_lt_of_ge hge
        simp only [hge, hnotlt, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.cast_add,
          Nat.cast_one, add_zero]
        have hYge : b - a ≤ max (X (k + 1) ω - a) 0 :=
          le_trans (by linarith) (le_max_left _ _)
        linarith
      · -- Keep holding!
        have hlt : X (k + 1) ω < b := lt_of_not_ge hge
        simp only [hge, hlt, decide_true, ↓reduceIte, add_zero]
        linarith
    · -- Not holding at step `k`: `G (k+1) = G k`, `U (k+1) = U k`!
      have hk' : holdState X a b k ω = false := Bool.eq_false_iff.mpr hk
      simp only [hk', Bool.false_eq_true, ↓reduceIte, false_and, add_zero] at ih ⊢
      by_cases hle : X (k + 1) ω ≤ a
      · simp only [hle, decide_true, ↓reduceIte, max_eq_right (sub_nonpos.mpr hle), add_zero]
        exact ih
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact ih

/-- **Doob's Upcrossing Inequality (1953)** (proved 100% from scratch):
    For any submartingale `X`, `a < b`, and `N : ℕ`,
    `(b - a) * ∫ ω, (upcrossings X a b N ω : ℝ) ∂μ ≤ ∫ ω, max (X N ω - a) 0 ∂μ - ∫ ω, max (X 0 ω - a) 0 ∂μ`. -/
theorem doob_upcrossing_inequality [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (hX : IsSubmartingale μ ℱ X)
    {a b : ℝ} (hab : a < b) (N : ℕ) :
    (b - a) * ∫ ω, (upcrossings X a b N ω : ℝ) ∂μ ≤
      ∫ ω, max (X N ω - a) 0 ∂μ - ∫ ω, max (X 0 ω - a) 0 ∂μ := by
  let Y : ℕ → Ω → ℝ := fun k ω => max (X k ω - a) 0
  have hY : IsSubmartingale μ ℱ Y := hX.pos_sub a
  -- Step 1: `tradingGain` is integrable and `∫ G N ≤ ∫ Y N - ∫ Y 0`!
  have hG_int_le : Integrable (tradingGain X a b N) μ ∧
      ∫ ω, tradingGain X a b N ω ∂μ ≤ ∫ ω, Y N ω ∂μ - ∫ ω, Y 0 ω ∂μ := by
    induction N with
    | zero =>
      refine ⟨by simp [tradingGain], ?_⟩
      simp [tradingGain]
    | succ k ih =>
      let Hk : Set Ω := {ω | holdState X a b k ω = true}
      have hHk_F : MeasurableSet[ℱ k] Hk := holdState_measurable hX.filt hX.adapted a b k
      have hHk_m : MeasurableSet[m₀] Hk := hX.filt.le_ambient k _ hHk_F
      have hstep_eq : tradingGain X a b (k + 1) =
          fun ω => tradingGain X a b k ω + Hk.indicator (fun ω => Y (k + 1) ω - Y k ω) ω := by
        funext ω
        simp only [tradingGain, Y]
        congr 1
        by_cases h : holdState X a b k ω = true
        · rw [Set.indicator_of_mem h]; simp [h]
        · rw [Set.indicator_of_notMem h]; simp [h]
      have hind_int : Integrable (Hk.indicator (fun ω => Y (k + 1) ω - Y k ω)) μ :=
        ((hY.integrable (k + 1)).sub (hY.integrable k)).indicator hHk_m
      rw [hstep_eq]
      refine ⟨ih.1.add hind_int, ?_⟩
      rw [integral_add ih.1 hind_int, integral_indicator hHk_m,
          integral_sub (hY.integrable (k + 1)).integrableOn (hY.integrable k).integrableOn]
      -- On `Hkᶜ ∈ ℱ k`, `∫_{Hkᶜ} Y k ≤ ∫_{Hkᶜ} Y (k+1)` by submartingality of `Y`!
      have hcompl_sub : ∫ ω in Hkᶜ, Y k ω ∂μ ≤ ∫ ω in Hkᶜ, Y (k + 1) ω ∂μ :=
        hY.submart k Hkᶜ hHk_F.compl
      have hsplit_k : ∫ ω in Hk, Y k ω ∂μ + ∫ ω in Hkᶜ, Y k ω ∂μ = ∫ ω, Y k ω ∂μ :=
        integral_add_compl hHk_m (hY.integrable k)
      have hsplit_k1 : ∫ ω in Hk, Y (k + 1) ω ∂μ + ∫ ω in Hkᶜ, Y (k + 1) ω ∂μ = ∫ ω, Y (k + 1) ω ∂μ :=
        integral_add_compl hHk_m (hY.integrable (k + 1))
      linarith [ih.2]
  -- Step 2: `upcrossings` is bounded by `N` and measurable, hence integrable!
  have hU_int : Integrable (fun ω => (upcrossings X a b N ω : ℝ)) μ := by
    refine Integrable.of_bound (upcrossings_measurable hX.filt hX.adapted a b N).aestronglyMeasurable
      (N : ℝ) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast upcrossings_le X a b N ω
  -- Step 3: Integrate the pointwise inequality `(b - a) * U_N ≤ G_N`!
  have hpt : ∀ ω, (b - a) * (upcrossings X a b N ω : ℝ) ≤ tradingGain X a b N ω := by
    intro ω
    have h1 := upcrossings_pointwise_gain X hab N ω
    have h2 : 0 ≤ (if holdState X a b N ω then max (X N ω - a) 0 else 0) := by
      split_ifs
      · exact le_max_right _ _
      · exact le_rfl
    linarith
  have hint_le : ∫ ω, (b - a) * (upcrossings X a b N ω : ℝ) ∂μ ≤ ∫ ω, tradingGain X a b N ω ∂μ :=
    integral_mono (hU_int.const_mul (b - a)) hG_int_le.1 hpt
  rw [integral_const_mul] at hint_le
  exact le_trans hint_le hG_int_le.2

/-! ## Section 4: Doob's Almost-Sure Martingale Convergence Theorem (1953) -/

/-- If a real sequence oscillates below `a` and above `b` (`a < b`) infinitely often,
    its upcrossing count `upcrossings X a b N ω` is unbounded! -/
lemma upcrossings_unbounded_of_oscillate {X : ℕ → Ω → ℝ} {a b : ℝ} (_hab : a < b) {ω : Ω}
    (hlo : ∀ n, ∃ k ≥ n, X k ω < a) (hhi : ∀ n, ∃ k ≥ n, b < X k ω) :
    ∀ m : ℕ, ∃ N : ℕ, m ≤ upcrossings X a b N ω := by
  intro m
  induction m with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨N, hN⟩ := ih
    -- First reach an index `k₁ ≥ N` where `holdState X a b k₁ ω = true`!
    have hex_hold : ∃ k₁ ≥ N, holdState X a b k₁ ω = true := by
      by_cases hH : holdState X a b N ω = true
      · exact ⟨N, le_rfl, hH⟩
      · obtain ⟨k, hkN, hka⟩ := hlo (N + 1)
        have hfalse : holdState X a b N ω = false := Bool.eq_false_iff.mpr hH
        -- Find first `j > N` with `holdState X a b j ω = true` (at worst `k`, since `X k < a`!).
        have hex_j : ∃ d : ℕ, holdState X a b (N + d) ω = true := by
          by_cases hprev : holdState X a b (k - 1) ω = true
          · refine ⟨k - 1 - N, ?_⟩
            have hidx : N + (k - 1 - N) = k - 1 := by omega
            rwa [hidx]
          · refine ⟨k - N, ?_⟩
            have heq : N + (k - N) = (k - 1) + 1 := by omega
            rw [heq, holdState]
            have hf : holdState X a b (k - 1) ω = false := Bool.eq_false_iff.mpr hprev
            have hle : X ((k - 1) + 1) ω ≤ a := by
              have : (k - 1) + 1 = k := by omega
              rw [this]; exact le_of_lt hka
            simp [hf, hle]
        obtain ⟨d, hd⟩ := hex_j
        exact ⟨N + d, Nat.le_add_right N d, hd⟩
    obtain ⟨k₁, hk₁N, hk₁_hold⟩ := hex_hold
    -- Now pick the FIRST `d ≥ 1` with `b ≤ X (k₁ + d) ω`!
    obtain ⟨k₂, hk₂, hk₂b⟩ := hhi (k₁ + 1)
    have hex_hit : ∃ d : ℕ, b ≤ X (k₁ + (d + 1)) ω := by
      refine ⟨k₂ - k₁ - 1, ?_⟩
      have hidx : k₁ + (k₂ - k₁ - 1 + 1) = k₂ := by omega
      rw [hidx]; exact le_of_lt hk₂b
    classical
    let d₀ := Nat.find hex_hit
    have hd₀_ge : b ≤ X (k₁ + (d₀ + 1)) ω := Nat.find_spec hex_hit
    have hstill_hold : ∀ j ≤ d₀, holdState X a b (k₁ + j) ω = true := by
      intro j hj
      induction j with
      | zero => simpa using hk₁_hold
      | succ j ihj =>
        have hlt_b : X (k₁ + (j + 1)) ω < b :=
          lt_of_not_ge (Nat.find_min hex_hit (by omega : j < d₀))
        have heq : k₁ + (j + 1) = (k₁ + j) + 1 := by omega
        rw [heq] at hlt_b ⊢
        rw [holdState, ihj (Nat.le_of_succ_le hj)]
        simp [hlt_b]
    have hhold_prev : holdState X a b (k₁ + d₀) ω = true := hstill_hold d₀ le_rfl
    refine ⟨(k₁ + d₀) + 1, ?_⟩
    have hstep : upcrossings X a b ((k₁ + d₀) + 1) ω = upcrossings X a b (k₁ + d₀) ω + 1 := by
      dsimp only [upcrossings]
      have hge' : b ≤ X ((k₁ + d₀) + 1) ω := by
        have : (k₁ + d₀) + 1 = k₁ + (d₀ + 1) := by omega
        rwa [this]
      simp [hhold_prev, hge']
    have hmono : upcrossings X a b N ω ≤ upcrossings X a b (k₁ + d₀) ω :=
      upcrossings_mono X a b ω (by omega)
    omega

/-- **Doob's Almost-Sure Martingale Convergence Theorem (1953)** (proved 100% from scratch):
    For any `L¹`-bounded submartingale `X` on a finite measure space (`∀ n, ∫ max (X n) 0 ≤ M`),
    `X n ω` converges to a finite real limit for `μ`-almost every `ω`. -/
theorem doob_martingale_convergence [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (hX : IsSubmartingale μ ℱ X)
    {M : ℝ} (hM : ∀ n, ∫ ω, max (X n ω) 0 ∂μ ≤ M) :
    ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun n => X n ω) atTop (nhds L) := by
  -- Step 1: For every rational pair `p < q`, the oscillation set `Osc p q` has measure `0`!
  let Osc : ℚ → ℚ → Set Ω := fun p q =>
    {ω | (∀ n, ∃ k ≥ n, X k ω < (p : ℝ)) ∧ (∀ n, ∃ k ≥ n, (q : ℝ) < X k ω)}
  have hOsc_null : ∀ p q : ℚ, p < q → μ (Osc p q) = 0 := by
    intro p q hpq
    have hpqR : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
    -- Uniform bound on `∫ upcrossings X p q N`:
    let B : ℝ := (M + |↑p| * (μ Set.univ).toReal) / ((q : ℝ) - (p : ℝ))
    have hU_bound : ∀ N : ℕ, ∫ ω, (upcrossings X (p : ℝ) (q : ℝ) N ω : ℝ) ∂μ ≤ B := by
      intro N
      have hup := doob_upcrossing_inequality hX hpqR N
      have hmax_le : ∀ ω, max (X N ω - (p : ℝ)) 0 ≤ max (X N ω) 0 + |(p : ℝ)| := fun ω => by
        rcases le_max_iff.mp (le_refl (max (X N ω - (p : ℝ)) 0)) with h | h
        · have : X N ω - (p : ℝ) ≤ max (X N ω) 0 + |(p : ℝ)| := by
            linarith [le_max_left (X N ω) 0, neg_le_abs (p : ℝ)]
          exact max_le this (by linarith [le_max_right (X N ω) 0, abs_nonneg (p : ℝ)])
        · exact max_le (by linarith [le_max_left (X N ω) 0, neg_le_abs (p : ℝ)])
            (by linarith [le_max_right (X N ω) 0, abs_nonneg (p : ℝ)])
      have hint_max : ∫ ω, max (X N ω - (p : ℝ)) 0 ∂μ ≤ M + |(p : ℝ)| * (μ Set.univ).toReal := by
        have hpos_int : Integrable (fun ω => max (X N ω) 0) μ :=
          (hX.integrable N).sup (integrable_const 0)
        have hle1 : ∫ ω, max (X N ω - (p : ℝ)) 0 ∂μ ≤ ∫ ω, (max (X N ω) 0 + |(p : ℝ)|) ∂μ :=
          integral_mono (((hX.integrable N).sub (integrable_const _)).sup (integrable_const 0))
            (hpos_int.add (integrable_const |(p : ℝ)|)) hmax_le
        rw [integral_add hpos_int (integrable_const _), integral_const, smul_eq_mul, Measure.real_def,
            mul_comm] at hle1
        linarith [hM N]
      have h0_nn : 0 ≤ ∫ ω, max (X 0 ω - (p : ℝ)) 0 ∂μ := integral_nonneg fun _ => le_max_right _ _
      rw [le_div_iff₀ (sub_pos.mpr hpqR)]
      linarith
    -- Show `μ (Osc p q) ≤ ENNReal.ofReal (B / m)` for EVERY `m ≥ 1`!
    have hle_m : ∀ m : ℕ, 1 ≤ m → μ (Osc p q) ≤ ENNReal.ofReal (B / (m : ℝ)) := by
      intro m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hsub : Osc p q ⊆ ⋃ N : ℕ, {ω | (m : ℝ) ≤ (upcrossings X (p : ℝ) (q : ℝ) N ω : ℝ)} := by
        intro ω ⟨hlo, hhi⟩
        obtain ⟨N, hN⟩ := upcrossings_unbounded_of_oscillate hpqR hlo hhi m
        exact Set.mem_iUnion.mpr ⟨N, by exact_mod_cast hN⟩
      have hmono_set : Monotone (fun N => {ω | (m : ℝ) ≤ (upcrossings X (p : ℝ) (q : ℝ) N ω : ℝ)}) := by
        intro i j hij ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        exact le_trans hω (by exact_mod_cast upcrossings_mono X (p : ℝ) (q : ℝ) ω hij)
      have hmarkov : ∀ N : ℕ, μ {ω | (m : ℝ) ≤ (upcrossings X (p : ℝ) (q : ℝ) N ω : ℝ)} ≤
          ENNReal.ofReal (B / (m : ℝ)) := by
        intro N
        let A := {ω | (m : ℝ) ≤ (upcrossings X (p : ℝ) (q : ℝ) N ω : ℝ)}
        have hA_m : MeasurableSet[m₀] A :=
          (upcrossings_measurable hX.filt hX.adapted (p : ℝ) (q : ℝ) N) measurableSet_Ici
        have hU_int : Integrable (fun ω => (upcrossings X (p : ℝ) (q : ℝ) N ω : ℝ)) μ :=
          Integrable.of_bound (upcrossings_measurable hX.filt hX.adapted (p : ℝ) (q : ℝ) N).aestronglyMeasurable
            (N : ℝ) (ae_of_all _ fun ω => by
              rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast upcrossings_le X (p : ℝ) (q : ℝ) N ω)
        have hreal : (m : ℝ) * (μ A).toReal ≤ B := by
          calc (m : ℝ) * (μ A).toReal
              = ∫ _ in A, (m : ℝ) ∂μ := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
            _ ≤ ∫ ω in A, (upcrossings X (p : ℝ) (q : ℝ) N ω : ℝ) ∂μ :=
                setIntegral_mono_on (integrableOn_const (measure_ne_top μ A)) hU_int.integrableOn hA_m fun _ h => h
            _ ≤ ∫ ω, (upcrossings X (p : ℝ) (q : ℝ) N ω : ℝ) ∂μ :=
                setIntegral_le_integral hU_int (ae_of_all _ fun _ => Nat.cast_nonneg _)
            _ ≤ B := hU_bound N
        have hreal' : (μ A).toReal ≤ B / (m : ℝ) := by rw [le_div_iff₀ hm_pos]; linarith
        calc μ A = ENNReal.ofReal (μ A).toReal := (ENNReal.ofReal_toReal (measure_ne_top μ A)).symm
          _ ≤ ENNReal.ofReal (B / (m : ℝ)) := ENNReal.ofReal_le_ofReal hreal'
      calc μ (Osc p q)
          ≤ μ (⋃ N : ℕ, {ω | (m : ℝ) ≤ (upcrossings X (p : ℝ) (q : ℝ) N ω : ℝ)}) := measure_mono hsub
        _ = ⨆ N : ℕ, μ {ω | (m : ℝ) ≤ (upcrossings X (p : ℝ) (q : ℝ) N ω : ℝ)} := hmono_set.measure_iUnion
        _ ≤ ENNReal.ofReal (B / (m : ℝ)) := iSup_le hmarkov
    by_contra hne0
    have hrpos : 0 < (μ (Osc p q)).toReal := ENNReal.toReal_pos hne0 (measure_ne_top μ _)
    obtain ⟨m, hm⟩ := exists_nat_gt (max B 1 / (μ (Osc p q)).toReal)
    let m₁ := max m 1
    have h1 := hle_m m₁ (le_max_right m 1)
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by positivity
    have hB_le : B / (m₁ : ℝ) ≤ max B 1 / (m₁ : ℝ) :=
      div_le_div_of_nonneg_right (le_max_left B 1) (le_of_lt hm1_pos)
    have hmax_pos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have htoR : (ENNReal.ofReal (B / (m₁ : ℝ))).toReal ≤ max B 1 / (m₁ : ℝ) := by
      by_cases hBn : 0 ≤ B / (m₁ : ℝ)
      · rw [ENNReal.toReal_ofReal hBn]; exact hB_le
      · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hBn), ENNReal.toReal_zero]; positivity
    have hlt : max B 1 / (m₁ : ℝ) < (μ (Osc p q)).toReal := by
      rw [div_lt_iff₀ hm1_pos]
      have h1' : max B 1 < (m : ℝ) * (μ (Osc p q)).toReal := (div_lt_iff₀ hrpos).mp hm
      have h2' : (m : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast le_max_left m 1
      nlinarith
    linarith
  -- Step 2: Uniform `L¹` bound `∫ |X n| ≤ 2 * M - ∫ X 0` gives `liminf |X n| < ∞` a.e. via Fatou!
  let K : ℝ := 2 * M - ∫ ω, X 0 ω ∂μ
  have hL1_bound : ∀ n : ℕ, ∫ ω, |X n ω| ∂μ ≤ K := by
    intro n
    have habs_eq : ∀ ω, |X n ω| = 2 * max (X n ω) 0 - X n ω := fun ω => by
      rcases le_or_gt 0 (X n ω) with h | h
      · rw [abs_of_nonneg h, max_eq_left h]; ring
      · rw [abs_of_neg h, max_eq_right (le_of_lt h)]; ring
    have hpos_int : Integrable (fun ω => max (X n ω) 0) μ := (hX.integrable n).sup (integrable_const 0)
    have hmean_mono : ∫ ω, X 0 ω ∂μ ≤ ∫ ω, X n ω ∂μ := by
      have h := hX.submart_le (Nat.zero_le n) (@MeasurableSet.univ Ω (ℱ 0))
      simpa using h
    calc ∫ ω, |X n ω| ∂μ
        = ∫ ω, (2 * max (X n ω) 0 - X n ω) ∂μ := integral_congr_ae (ae_of_all _ habs_eq)
      _ = 2 * (∫ ω, max (X n ω) 0 ∂μ) - ∫ ω, X n ω ∂μ := by
          rw [integral_sub (hpos_int.const_mul 2) (hX.integrable n), integral_const_mul]
      _ ≤ 2 * M - ∫ ω, X 0 ω ∂μ := by linarith [hM n, hmean_mono]
  -- Let `InfSet = {ω | ∀ R : ℕ, ∃ N, ∀ n ≥ N, (R : ℝ) ≤ |X n ω|}` (divergence to `±∞`).
  let InfSet : Set Ω := {ω | ∀ R : ℕ, ∃ N : ℕ, ∀ n ≥ N, (R : ℝ) ≤ |X n ω|}
  have hInf_null : μ InfSet = 0 := by
    have hK_nn : 0 ≤ K := le_trans (integral_nonneg fun _ => abs_nonneg _) (hL1_bound 0)
    have hfatou : ∫⁻ ω, liminf (fun n => ENNReal.ofReal |X n ω|) atTop ∂μ ≤ ENNReal.ofReal K := by
      calc ∫⁻ ω, liminf (fun n => ENNReal.ofReal |X n ω|) atTop ∂μ
          ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal |X n ω| ∂μ) atTop :=
            lintegral_liminf_le fun n =>
              ENNReal.measurable_ofReal.comp ((hX.adapted n).mono (hX.filt.le_ambient n) le_rfl).abs
        _ ≤ ENNReal.ofReal K := by
            refine liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall fun n => ?_))
            rw [← ofReal_integral_eq_lintegral_ofReal (hX.integrable n).abs (ae_of_all _ fun _ => abs_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (hL1_bound n)
    have hsub_top : InfSet ⊆ {ω | liminf (fun n => ENNReal.ofReal |X n ω|) atTop = ⊤} := by
      intro ω hω
      change liminf (fun n => ENNReal.ofReal |X n ω|) atTop = ⊤
      refine top_unique (le_of_forall_lt_imp_le_of_dense fun c hc => ?_)
      obtain ⟨R, hR⟩ := exists_nat_gt c.toReal
      obtain ⟨N, hN⟩ := hω R
      have hc_le : c ≤ ENNReal.ofReal (R : ℝ) := by
        rw [← ENNReal.ofReal_toReal (ne_top_of_lt hc)]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hR)
      refine le_trans hc_le (le_liminf_of_le (by isBoundedDefault) ?_)
      filter_upwards [eventually_ge_atTop N] with n hn
      exact ENNReal.ofReal_le_ofReal (hN n hn)
    have htop_null : μ {ω | liminf (fun n => ENNReal.ofReal |X n ω|) atTop = ⊤} = 0 := by
      have hae := ae_lt_top' (AEMeasurable.liminf fun n =>
        (ENNReal.measurable_ofReal.comp ((hX.adapted n).mono (hX.filt.le_ambient n) le_rfl).abs).aemeasurable)
        (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top).ne
      rw [ae_iff] at hae
      convert hae using 2
      ext ω
      simp [lt_top_iff_ne_top]
    exact measure_mono_null hsub_top htop_null
  -- Step 3: Outside the null union `InfSet ∪ ⋃_{p < q} Osc p q`, `X n ω` is Cauchy, hence converges!
  let BadAll : Set Ω := InfSet ∪ ⋃ p : ℚ, ⋃ q : ℚ, if p < q then Osc p q else ∅
  have hBad_null : μ BadAll = 0 := by
    refine le_antisymm ?_ zero_le
    calc μ BadAll
        ≤ μ InfSet + μ (⋃ p : ℚ, ⋃ q : ℚ, if p < q then Osc p q else ∅) := measure_union_le _ _
      _ = 0 + 0 := by
          rw [hInf_null, measure_iUnion_null fun p => measure_iUnion_null fun q => by
            split_ifs with h
            · exact hOsc_null p q h
            · simp]
      _ = 0 := add_zero 0
  filter_upwards [compl_mem_ae_iff.mpr hBad_null] with ω hω
  have hnotInf : ω ∉ InfSet := fun h => hω (Or.inl h)
  have hnotOsc : ∀ p q : ℚ, p < q → ω ∉ Osc p q := fun p q hpq h => by
    apply hω; right
    refine Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨q, ?_⟩⟩
    simpa only [hpq, ↓reduceIte] using h
  -- First show `X n ω` is bounded (if unbounded, either `|X n| → ∞` contradicting `hnotInf`,
  -- or `X` hits both a bounded band and arbitrarily large values contradicting `hnotOsc`!)
  simp only [InfSet, Set.mem_ofPred_eq, not_forall, not_exists] at hnotInf
  obtain ⟨R, hR⟩ := hnotInf
  have hinf_small : ∀ N : ℕ, ∃ n ≥ N, |X n ω| < (R : ℝ) := by
    intro N
    have h := hR N
    push Not at h
    obtain ⟨n, hn, hlt⟩ := h
    exact ⟨n, hn, hlt⟩
  have hCauchy : CauchySeq (fun n => X n ω) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    by_contra hnotC
    -- Wait: if NOT Cauchy, there exists a rational interval `(p, q)` crossed infinitely often?
    -- Actually, show first `X n ω` is eventually inside `[-(R+1), R+1]`!
    have hev_bdd : ∃ N₀ : ℕ, ∀ n ≥ N₀, |X n ω| ≤ (R : ℝ) + 1 := by
      by_contra hunb
      push Not at hunb
      -- Either `X n > R + 1` i.o. (crosses `(R, R + 1)` i.o.!) or `X n < -(R + 1)` i.o. (crosses `(-(R+1), -R)` i.o.!)
      have hpos_or_neg : (∀ N, ∃ n ≥ N, (R : ℝ) + 1 < X n ω) ∨
          (∀ N, ∃ n ≥ N, X n ω < -((R : ℝ) + 1)) := by
        by_contra hneither
        push Not at hneither
        obtain ⟨⟨N₁, hN₁⟩, ⟨N₂, hN₂⟩⟩ := hneither
        obtain ⟨n, hn, hbig⟩ := hunb (max N₁ N₂)
        have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
        have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
        exact not_le_of_gt hbig (abs_le.mpr ⟨by linarith, h1⟩)
      rcases hpos_or_neg with hpos | hneg
      · apply hnotOsc (R : ℚ) ((R : ℚ) + 1) (by linarith)
        refine ⟨fun N => ?_, fun N => ?_⟩
        · obtain ⟨n, hn, hlt⟩ := hinf_small N
          exact ⟨n, hn, by push_cast; exact (abs_lt.mp hlt).2⟩
        · obtain ⟨n, hn, hgt⟩ := hpos N
          exact ⟨n, hn, by push_cast; exact hgt⟩
      · apply hnotOsc (-((R : ℚ) + 1)) (-(R : ℚ)) (by linarith)
        refine ⟨fun N => ?_, fun N => ?_⟩
        · obtain ⟨n, hn, hlt⟩ := hneg N
          exact ⟨n, hn, by push_cast; exact hlt⟩
        · obtain ⟨n, hn, hgt⟩ := hinf_small N
          exact ⟨n, hn, by push_cast; exact (abs_lt.mp hgt).1⟩
    obtain ⟨N₀, hN₀⟩ := hev_bdd
    -- Cover `[-(R+1), R+1]` by finitely many rational intervals of width `< ε / 2`!
    -- Even simpler: by Bolzano–Weierstrass on compact `[-(R+1), R+1]`, if not Cauchy, there exist
    -- two distinct cluster points `u < v`, hence rationals `u < p < q < v` crossed i.o.!
    have hnot_all : ∀ N : ℕ, ∃ m ≥ N, ∃ n ≥ N, ε ≤ |X m ω - X n ω| := by
      push Not at hnotC
      intro N
      obtain ⟨m, hm, n, hn, hdist⟩ := hnotC N
      rw [Real.dist_eq] at hdist
      exact ⟨m, hm, n, hn, hdist⟩
    -- Build strictly increasing indices `m_k, n_k` with `|X (m_k) - X (n_k)| ≥ ε`!
    have hpair_seq : ∃ s t : ℕ → ℕ, StrictMono s ∧ StrictMono t ∧
        ∀ k, N₀ ≤ s k ∧ N₀ ≤ t k ∧ ε ≤ |X (s k) ω - X (t k) ω| := by
      let nextPair : ℕ → ℕ × ℕ := fun start =>
        (Classical.choose (hnot_all start),
         Classical.choose (Classical.choose_spec (hnot_all start)).2)
      have hnext_spec : ∀ start,
          start ≤ (nextPair start).1 ∧ start ≤ (nextPair start).2 ∧
          ε ≤ |X (nextPair start).1 ω - X (nextPair start).2 ω| := fun start =>
        ⟨(Classical.choose_spec (hnot_all start)).1,
         (Classical.choose_spec (Classical.choose_spec (hnot_all start)).2).1,
         (Classical.choose_spec (Classical.choose_spec (hnot_all start)).2).2⟩
      let stepAux : ℕ → ℕ × ℕ := Nat.rec (N₀, N₀) fun _ prev =>
        nextPair (max (max prev.1 prev.2 + 1) N₀)
      have hstep_succ : ∀ k, stepAux (k + 1) =
          nextPair (max (max (stepAux k).1 (stepAux k).2 + 1) N₀) := fun _ => rfl
      refine ⟨fun k => (stepAux (k + 1)).1, fun k => (stepAux (k + 1)).2, ?_, ?_, ?_⟩
      · refine strictMono_nat_of_lt_succ fun k => ?_
        rw [hstep_succ (k + 1)]
        have hsp := (hnext_spec (max (max (stepAux (k + 1)).1 (stepAux (k + 1)).2 + 1) N₀)).1
        omega
      · refine strictMono_nat_of_lt_succ fun k => ?_
        rw [hstep_succ (k + 1)]
        have hsp := (hnext_spec (max (max (stepAux (k + 1)).1 (stepAux (k + 1)).2 + 1) N₀)).2.1
        omega
      · intro k
        dsimp only
        rw [hstep_succ k]
        have hsp := hnext_spec (max (max (stepAux k).1 (stepAux k).2 + 1) N₀)
        exact ⟨le_trans (le_max_right _ _) hsp.1, le_trans (le_max_right _ _) hsp.2.1, hsp.2.2⟩
    obtain ⟨s, t, hs_mono, ht_mono, hst⟩ := hpair_seq
    -- Extract convergent subsequences `(X (s (φ k)), X (t (φ k))) → (L₁, L₂)` in compact `Icc × Icc`!
    have hcomp : IsCompact (Set.Icc (-((R : ℝ) + 1)) ((R : ℝ) + 1) ×ˢ Set.Icc (-((R : ℝ) + 1)) ((R : ℝ) + 1)) :=
      isCompact_Icc.prod isCompact_Icc
    have hmem_box : ∀ k, (X (s k) ω, X (t k) ω) ∈
        Set.Icc (-((R : ℝ) + 1)) ((R : ℝ) + 1) ×ˢ Set.Icc (-((R : ℝ) + 1)) ((R : ℝ) + 1) := fun k =>
      ⟨abs_le.mp (hN₀ (s k) (hst k).1), abs_le.mp (hN₀ (t k) (hst k).2.1)⟩
    obtain ⟨⟨L₁, L₂⟩, _, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hmem_box
    have hL₁_tend : Tendsto (fun k => X (s (φ k)) ω) atTop (nhds L₁) :=
      (continuous_fst.tendsto (L₁, L₂)).comp hφ_tend
    have hL₂_tend : Tendsto (fun k => X (t (φ k)) ω) atTop (nhds L₂) :=
      (continuous_snd.tendsto (L₁, L₂)).comp hφ_tend
    have hgapL : ε ≤ |L₁ - L₂| := by
      have hdiff_tend : Tendsto (fun k => |X (s (φ k)) ω - X (t (φ k)) ω|) atTop (nhds |L₁ - L₂|) :=
        (hL₁_tend.sub hL₂_tend).abs
      exact ge_of_tendsto' hdiff_tend fun k => (hst (φ k)).2.2
    have hneL : L₁ ≠ L₂ := fun h => by rw [h, sub_self, abs_zero] at hgapL; linarith
    -- Pick rationals `p < q` strictly between `min L₁ L₂` and `max L₁ L₂`!
    rcases lt_or_gt_of_ne hneL with hlt | hgt
    · obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
      have hpq : p < q := by exact_mod_cast hq1
      apply hnotOsc p q hpq
      refine ⟨fun N => ?_, fun N => ?_⟩
      · have hev := hL₁_tend.eventually (gt_mem_nhds hp1)
        obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
        let k := max K₀ N
        exact ⟨s (φ k), le_trans (le_max_right K₀ N) (le_trans (hφ_mono.id_le k) (hs_mono.id_le (φ k))),
          hK₀ k (le_max_left K₀ N)⟩
      · have hev := hL₂_tend.eventually (lt_mem_nhds hq2)
        obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
        let k := max K₀ N
        exact ⟨t (φ k), le_trans (le_max_right K₀ N) (le_trans (hφ_mono.id_le k) (ht_mono.id_le (φ k))),
          hK₀ k (le_max_left K₀ N)⟩
    · obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hgt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
      have hpq : p < q := by exact_mod_cast hq1
      apply hnotOsc p q hpq
      refine ⟨fun N => ?_, fun N => ?_⟩
      · have hev := hL₂_tend.eventually (gt_mem_nhds hp1)
        obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
        let k := max K₀ N
        exact ⟨t (φ k), le_trans (le_max_right K₀ N) (le_trans (hφ_mono.id_le k) (ht_mono.id_le (φ k))),
          hK₀ k (le_max_left K₀ N)⟩
      · have hev := hL₁_tend.eventually (lt_mem_nhds hq2)
        obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
        let k := max K₀ N
        exact ⟨s (φ k), le_trans (le_max_right K₀ N) (le_trans (hφ_mono.id_le k) (hs_mono.id_le (φ k))),
          hK₀ k (le_max_left K₀ N)⟩
  exact cauchySeq_tendsto_of_complete hCauchy

end DoobMartingaleConvergence
