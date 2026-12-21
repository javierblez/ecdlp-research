import Mathlib

/-!
# The Marcinkiewicz Real Interpolation Theorem (1939) & Layer-Cake Distribution Theory

A 100%-from-scratch Lean 4 + Mathlib formalization of real interpolation for quasi-sublinear
operators on arbitrary `σ`-finite measure spaces `(X, μ)` and `(Y, ν)`:

1. **Distribution Function, Chebyshev Inequality, & 1D Power Integrals** (`distrib`,
   `distrib_quasi_sublinear`, `chebyshev_distrib`, `strong_type_implies_weak_type`,
   `lintegral_rpow_Ioo`, `lintegral_rpow_Ioi`): Exact improper Lebesgue power integrals proved
   from scratch via FTC and monotone convergence (`lintegral_iUnion`).
2. **Layer-Cake Cavalieri Formula & Truncation Tonelli Identities** (`layer_cake_lintegral`,
   `lintegral_truncHigh_tail`, `lintegral_truncLow_tail`): Full Tonelli proof of
   `∫⁻ |f|^p dμ = ∫⁻_{t > 0} p t^{p-1} μ({|f| > t}) dt` and exact `L^{p₀}` / `L^{p₁}` tail
   integrals of the threshold truncations `f = truncHigh (γ t) f + truncLow (γ t) f`.
3. **Marcinkiewicz Interpolation — Weak-`(p₀, p₀)` + Strong-`(∞, ∞)` (1939)**
   (`marcinkiewicz_weak_inf`, `marcinkiewicz_weak_one_inf`): Sharp strong-`(p, p)` bound
   with exact constant `(p / (p - p₀)) * (2 K)^p * C₀^{p₀} * C_∞^{p - p₀}` for all `0 < p₀ < p`.
4. **Marcinkiewicz Interpolation — General Weak-`(p₀, p₀)` + Weak-`(p₁, p₁)` (1939)**
   (`marcinkiewicz_general_scale`, `marcinkiewicz_general_optimal`): Full weak-to-strong real
   interpolation for all `0 < p₀ < p < p₁`, optimizing the cutoff `γ = (C₀^{p₀} / C₁^{p₁})^{1/(p₁ - p₀)}`
   to obtain the exact interpolation constant
   `(2 K)^p * (p / (p - p₀) + p / (p₁ - p)) * C₀^{p θ} * C₁^{p (1 - θ)}` with
   `1 / p = θ / p₀ + (1 - θ) / p₁`.
-/

open Filter Topology MeasureTheory

namespace MarcinkiewiczInterpolation

/-! ## Section 1: Distribution Function, Quasi-Sublinearity, & 1D Power Integrals -/

/-- Distribution function `μ({x | t < |f x|})` of a real-valued function `f` on `(X, μ)`. -/
noncomputable def distrib {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (t : ℝ) : ENNReal :=
  μ {x | t < |f x|}

/-- `L^p` energy functional `∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ`. -/
noncomputable def lpEnergy {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ) (f : X → ℝ) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ

/-- A quasi-sublinear operator with constant `K > 0`: `|T (f₁ + f₂) y| ≤ K * (|T f₁ y| + |T f₂ y|)`. -/
def IsQuasiSublinear {X Y : Type*} (K : ℝ) (T : (X → ℝ) → (Y → ℝ)) : Prop :=
  0 < K ∧ ∀ f₁ f₂ : X → ℝ, ∀ y : Y, |T (f₁ + f₂) y| ≤ K * (|T f₁ y| + |T f₂ y|)

/-- Weak-type `(p, p)` bound with constant `C ≥ 0`. -/
def IsWeakType {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (T : (X → ℝ) → (Y → ℝ)) (p C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ f : X → ℝ, Measurable f → ∀ t : ℝ, 0 < t →
    distrib ν (T f) t ≤ ENNReal.ofReal ((C / t) ^ p) * lpEnergy μ p f

/-- Strong-type `(p, p)` bound with constant `C ≥ 0`. -/
def IsStrongType {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (T : (X → ℝ) → (Y → ℝ)) (p C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ f : X → ℝ, Measurable f →
    lpEnergy ν p (T f) ≤ ENNReal.ofReal (C ^ p) * lpEnergy μ p f

/-- Strong-type `(∞, ∞)` bound with constant `M ≥ 0`. -/
def IsStrongTypeInf {X Y : Type*} [MeasurableSpace X]
    (T : (X → ℝ) → (Y → ℝ)) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ f : X → ℝ, Measurable f → ∀ B : ℝ, 0 ≤ B →
    (∀ x, |f x| ≤ B) → ∀ y, |T f y| ≤ M * B

lemma distrib_antitone {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ)
    {s t : ℝ} (hst : s ≤ t) : distrib μ f t ≤ distrib μ f s :=
  measure_mono fun _ hx => lt_of_le_of_lt hst hx

lemma distrib_quasi_sublinear {X Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {K : ℝ} {T : (X → ℝ) → (Y → ℝ)} (hT : IsQuasiSublinear K T)
    (f₁ f₂ : X → ℝ) {t : ℝ} :
    distrib ν (T (f₁ + f₂)) t ≤
      distrib ν (T f₁) (t / (2 * K)) + distrib ν (T f₂) (t / (2 * K)) := by
  have hsub : {y | t < |T (f₁ + f₂) y|} ⊆
      {y | t / (2 * K) < |T f₁ y|} ∪ {y | t / (2 * K) < |T f₂ y|} := by
    intro y hy
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hy ⊢
    by_contra hboth
    push Not at hboth
    have hK := hT.1
    have h1 : |T f₁ y| ≤ t / (2 * K) := hboth.1
    have h2 : |T f₂ y| ≤ t / (2 * K) := hboth.2
    have hsum : K * (|T f₁ y| + |T f₂ y|) ≤ t := by
      have hle : |T f₁ y| + |T f₂ y| ≤ t / K := by
        have : t / (2 * K) + t / (2 * K) = t / K := by field_simp [ne_of_gt hK]; ring
        linarith
      calc K * (|T f₁ y| + |T f₂ y|) ≤ K * (t / K) := mul_le_mul_of_nonneg_left hle (le_of_lt hK)
        _ = t := mul_div_cancel₀ t (ne_of_gt hK)
    linarith [hT.2 f₁ f₂ y]
  exact le_trans (measure_mono hsub) (measure_union_le _ _)

/-- Markov / Chebyshev `L^p` inequality: `t^p * μ({|f| > t}) ≤ ∫⁻ |f|^p dμ`. -/
theorem chebyshev_distrib {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ} (hf : Measurable f) {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    ENNReal.ofReal (t ^ p) * distrib μ f t ≤ lpEnergy μ p f := by
  unfold distrib lpEnergy
  let S : Set X := {x | t < |f x|}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hf.abs
  have hle : ∀ x ∈ S, ENNReal.ofReal (t ^ p) ≤ ENNReal.ofReal (|f x| ^ p) := fun x hx =>
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_of_lt ht) (le_of_lt hx) (le_of_lt hp))
  calc ENNReal.ofReal (t ^ p) * μ S
      = ∫⁻ _x in S, ENNReal.ofReal (t ^ p) ∂μ := (setLIntegral_const S _).symm
    _ ≤ ∫⁻ x in S, ENNReal.ofReal (|f x| ^ p) ∂μ := setLIntegral_mono_ae' hSm (ae_of_all _ hle)
    _ ≤ ∫⁻ x in Set.univ, ENNReal.ofReal (|f x| ^ p) ∂μ := lintegral_mono_set (Set.subset_univ S)
    _ = ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ := by rw [Measure.restrict_univ]

/-- Every strong-type `(p, p)` operator is automatically weak-type `(p, p)` with the same constant. -/
theorem strong_type_implies_weak_type {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : (X → ℝ) → (Y → ℝ)} {p C : ℝ} (hp : 0 < p)
    (hmeas : ∀ f, Measurable f → Measurable (T f))
    (hstrong : IsStrongType μ ν T p C) :
    IsWeakType μ ν T p C := by
  refine ⟨hstrong.1, fun f hf t ht => ?_⟩
  have hch := chebyshev_distrib ν (hmeas f hf) hp ht
  have hst := hstrong.2 f hf
  have hcomb : ENNReal.ofReal (t ^ p) * distrib ν (T f) t ≤
      ENNReal.ofReal (C ^ p) * lpEnergy μ p f := le_trans hch hst
  have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have hmul : ENNReal.ofReal (t ^ p)⁻¹ * (ENNReal.ofReal (t ^ p) * distrib ν (T f) t) ≤
      ENNReal.ofReal (t ^ p)⁻¹ * (ENNReal.ofReal (C ^ p) * lpEnergy μ p f) :=
    mul_le_mul_of_nonneg_left hcomb zero_le
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (t ^ p)⁻¹),
      inv_mul_cancel₀ (ne_of_gt htp_pos), ENNReal.ofReal_one, one_mul,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (t ^ p)⁻¹)] at hmul
  have hpow : (t ^ p)⁻¹ * C ^ p = (C / t) ^ p := by
    rw [Real.div_rpow hstrong.1 (le_of_lt ht), div_eq_inv_mul]
  rwa [hpow] at hmul

/-- Exact 1D Lebesgue power integral on `(0, a)` for `α > 0` and `a ≥ 0`:
    `∫⁻ t in Ioo 0 a, ENNReal.ofReal (α * t ^ (α - 1)) = ENNReal.ofReal (a ^ α)`. -/
lemma lintegral_rpow_Ioo {α a : ℝ} (hα : 0 < α) (ha : 0 ≤ a) :
    ∫⁻ t in Set.Ioo (0 : ℝ) a, ENNReal.ofReal (α * t ^ (α - 1)) = ENNReal.ofReal (a ^ α) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow (ne_of_gt hα)]
  -- On every `[ε, a]` (`0 < ε < a`), FTC gives `∫⁻_{Ioc ε a} α t^(α-1) = ofReal (a^α - ε^α)`!
  have hftc : ∀ ε : ℝ, 0 < ε → ε < a →
      ∫⁻ t in Set.Ioc ε a, ENNReal.ofReal (α * t ^ (α - 1)) = ENNReal.ofReal (a ^ α - ε ^ α) := by
    intro ε hε hεa
    have hcont : ContinuousOn (fun t : ℝ => α * t ^ (α - 1)) (Set.uIcc ε a) := by
      rw [Set.uIcc_of_le (le_of_lt hεa)]
      intro t ht
      have ht_ne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hε ht.1)
      exact (continuousAt_const.mul (Real.continuousAt_rpow_const t (α - 1) (Or.inl ht_ne))).continuousWithinAt
    have hderiv : ∀ t ∈ Set.uIcc ε a, HasDerivAt (fun u : ℝ => u ^ α) (α * t ^ (α - 1)) t := by
      intro t ht
      rw [Set.uIcc_of_le (le_of_lt hεa)] at ht
      have ht_ne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hε ht.1)
      simpa using Real.hasDerivAt_rpow_const (p := α) (x := t) (Or.inl ht_ne)
    have hint_eq : ∫ t in ε..a, α * t ^ (α - 1) = a ^ α - ε ^ α :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
    have hset_eq : ∫ t in Set.Ioc ε a, α * t ^ (α - 1) = a ^ α - ε ^ α := by
      rw [← intervalIntegral.integral_of_le (le_of_lt hεa), hint_eq]
    have hnn : ∀ t ∈ Set.Ioc ε a, 0 ≤ α * t ^ (α - 1) := fun t ht =>
      mul_nonneg (le_of_lt hα) (Real.rpow_nonneg (le_of_lt (lt_trans hε ht.1)) _)
    have hint : IntegrableOn (fun t : ℝ => α * t ^ (α - 1)) (Set.Ioc ε a) volume := by
      have hcont' : ContinuousOn (fun t : ℝ => α * t ^ (α - 1)) (Set.Icc ε a) := by
        rwa [Set.uIcc_of_le (le_of_lt hεa)] at hcont
      exact hcont'.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc hnn), hset_eq]
  -- Monotone exhaustion `⋃ n, Ioc (a / (n + 2)) a = Ioc 0 a`, and `Ioo 0 a =ᵐ Ioc 0 a`!
  let s : ℕ → Set ℝ := fun n => Set.Ioc (a / ((n + 2 : ℕ) : ℝ)) a
  have hmono : Monotone s := fun m n hmn t ht => by
    have hle : a / ((n + 2 : ℕ) : ℝ) ≤ a / ((m + 2 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt ha_pos) (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
    exact ⟨lt_of_le_of_lt hle ht.1, ht.2⟩
  have hunion : (⋃ n : ℕ, s n) = Set.Ioc (0 : ℝ) a := by
    ext t; simp only [Set.mem_iUnion, s, Set.mem_Ioc]
    constructor
    · rintro ⟨n, h1, h2⟩; exact ⟨lt_trans (by positivity) h1, h2⟩
    · rintro ⟨ht0, hta⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (a / t)
      refine ⟨n, ?_, hta⟩
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ))]
      have h1 := (div_lt_iff₀ ht0).mp hn
      have h2 : (n : ℝ) < ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
  have hae : (Set.Ioo (0 : ℝ) a : Set ℝ) =ᵐ[volume] Set.Ioc (0 : ℝ) a :=
    MeasureTheory.Ioo_ae_eq_Ioc
  have hsup_eq : ∫⁻ t in ⋃ n : ℕ, s n, ENNReal.ofReal (α * t ^ (α - 1)) =
      ⨆ n : ℕ, ∫⁻ t in s n, ENNReal.ofReal (α * t ^ (α - 1)) := by
    let g : ℝ → ENNReal := fun t => ENNReal.ofReal (α * t ^ (α - 1))
    have hgm : Measurable g :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const (α - 1)))
    have hind : ∫⁻ t in ⋃ n : ℕ, s n, g t = ∫⁻ t, ⨆ n : ℕ, (s n).indicator g t := by
      rw [← lintegral_indicator (MeasurableSet.iUnion fun _ => measurableSet_Ioc)]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ ⋃ n : ℕ, s n
      · rw [Set.indicator_of_mem ht]
        obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp ht
        exact le_antisymm (le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀]))
          (iSup_le fun n => by by_cases h : t ∈ s n <;> simp [h])
      · rw [Set.indicator_of_notMem ht]
        have h0 : ∀ n, t ∉ s n := fun n hn => ht (Set.mem_iUnion.mpr ⟨n, hn⟩)
        simp [h0]
    rw [hind, lintegral_iSup (fun n => hgm.indicator measurableSet_Ioc)
      (fun m n hmn t => Set.indicator_le_indicator_of_subset (hmono hmn) (fun _ => zero_le) t)]
    refine iSup_congr fun n => lintegral_indicator measurableSet_Ioc g
  rw [setLIntegral_congr hae, ← hunion, hsup_eq]
  have hval : ∀ n : ℕ, ∫⁻ t in s n, ENNReal.ofReal (α * t ^ (α - 1)) =
      ENNReal.ofReal (a ^ α - (a / ((n + 2 : ℕ) : ℝ)) ^ α) := fun n =>
    hftc _ (by positivity) (div_lt_self ha_pos (by push_cast; linarith))
  simp_rw [hval]
  apply le_antisymm
  · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
    have hnn : 0 ≤ (a / ((n + 2 : ℕ) : ℝ)) ^ α := Real.rpow_nonneg (by positivity) _
    linarith
  · -- Lower bound via limit as `n → ∞`: `(a / (n + 2)) ^ α → 0`!
    have htend0 : Tendsto (fun n : ℕ => a / ((n + 2 : ℕ) : ℝ)) atTop (nhds 0) := by
      have hnat : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
      have hinv : Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hnat
      simpa [div_eq_mul_inv] using hinv.const_mul a
    have hpow0 : Tendsto (fun n : ℕ => (a / ((n + 2 : ℕ) : ℝ)) ^ α) atTop (nhds 0) := by
      have hcont0 : ContinuousAt (fun u : ℝ => u ^ α) 0 :=
        Real.continuousAt_rpow_const 0 α (Or.inr (le_of_lt hα))
      simpa [Function.comp_def, Real.zero_rpow (ne_of_gt hα)] using hcont0.tendsto.comp htend0
    have hsub_tend : Tendsto (fun n : ℕ => ENNReal.ofReal (a ^ α - (a / ((n + 2 : ℕ) : ℝ)) ^ α))
        atTop (nhds (ENNReal.ofReal (a ^ α))) := by
      have h1 : Tendsto (fun n : ℕ => a ^ α - (a / ((n + 2 : ℕ) : ℝ)) ^ α) atTop (nhds (a ^ α)) := by
        simpa using tendsto_const_nhds.sub hpow0
      exact (ENNReal.continuous_ofReal.tendsto _).comp h1
    exact le_of_tendsto hsub_tend
      (Eventually.of_forall fun n =>
        le_iSup (fun k : ℕ => ENNReal.ofReal (a ^ α - (a / ((k + 2 : ℕ) : ℝ)) ^ α)) n)

/-- Exact 1D improper Lebesgue power integral on `(a, ∞)` for `β > 0` and `a > 0`:
    `∫⁻ t in Ioi a, ENNReal.ofReal (β * t ^ (-(β + 1))) = ENNReal.ofReal (a ^ (-β))`. -/
lemma lintegral_rpow_Ioi {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    ∫⁻ t in Set.Ioi a, ENNReal.ofReal (β * t ^ (-(β + 1))) = ENNReal.ofReal (a ^ (-β)) := by
  have hftc : ∀ R : ℝ, a < R →
      ∫⁻ t in Set.Ioc a R, ENNReal.ofReal (β * t ^ (-(β + 1))) =
        ENNReal.ofReal (a ^ (-β) - R ^ (-β)) := by
    intro R hR
    have hcont : ContinuousOn (fun t : ℝ => β * t ^ (-(β + 1))) (Set.uIcc a R) := by
      rw [Set.uIcc_of_le (le_of_lt hR)]
      intro t ht
      have ht_ne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le ha ht.1)
      exact (continuousAt_const.mul (Real.continuousAt_rpow_const t (-(β + 1)) (Or.inl ht_ne))).continuousWithinAt
    have hderiv : ∀ t ∈ Set.uIcc a R, HasDerivAt (fun u : ℝ => -(u ^ (-β))) (β * t ^ (-(β + 1))) t := by
      intro t ht
      rw [Set.uIcc_of_le (le_of_lt hR)] at ht
      have ht_ne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le ha ht.1)
      have h1 := (Real.hasDerivAt_rpow_const (p := -β) (x := t) (Or.inl ht_ne)).neg
      convert h1 using 1
      have hexp : -β - 1 = -(β + 1) := by ring
      rw [hexp]; ring
    have hint_eq : ∫ t in a..R, β * t ^ (-(β + 1)) = a ^ (-β) - R ^ (-β) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]; ring
    have hset_eq : ∫ t in Set.Ioc a R, β * t ^ (-(β + 1)) = a ^ (-β) - R ^ (-β) := by
      rw [← intervalIntegral.integral_of_le (le_of_lt hR), hint_eq]
    have hnn : ∀ t ∈ Set.Ioc a R, 0 ≤ β * t ^ (-(β + 1)) := fun t ht =>
      mul_nonneg (le_of_lt hβ) (Real.rpow_nonneg (le_of_lt (lt_trans ha ht.1)) _)
    have hint : IntegrableOn (fun t : ℝ => β * t ^ (-(β + 1))) (Set.Ioc a R) volume := by
      have hcont' : ContinuousOn (fun t : ℝ => β * t ^ (-(β + 1))) (Set.Icc a R) := by
        rwa [Set.uIcc_of_le (le_of_lt hR)] at hcont
      exact hcont'.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc hnn), hset_eq]
  let s : ℕ → Set ℝ := fun n => Set.Ioc a (a + (n : ℝ) + 1)
  have hmono : Monotone s := fun m n hmn t ht =>
    ⟨ht.1, le_trans ht.2 (by have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; linarith)⟩
  have hunion : (⋃ n : ℕ, s n) = Set.Ioi a := by
    ext t; simp only [Set.mem_iUnion, s, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨_, h1, _⟩; exact h1
    · intro hta
      obtain ⟨n, hn⟩ := exists_nat_gt (t - a)
      exact ⟨n, hta, by linarith⟩
  have hsup_eq : ∫⁻ t in ⋃ n : ℕ, s n, ENNReal.ofReal (β * t ^ (-(β + 1))) =
      ⨆ n : ℕ, ∫⁻ t in s n, ENNReal.ofReal (β * t ^ (-(β + 1))) := by
    let g : ℝ → ENNReal := fun t => ENNReal.ofReal (β * t ^ (-(β + 1)))
    have hgm : Measurable g :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const (-(β + 1))))
    have hind : ∫⁻ t in ⋃ n : ℕ, s n, g t = ∫⁻ t, ⨆ n : ℕ, (s n).indicator g t := by
      rw [← lintegral_indicator (MeasurableSet.iUnion fun _ => measurableSet_Ioc)]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ ⋃ n : ℕ, s n
      · rw [Set.indicator_of_mem ht]
        obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp ht
        exact le_antisymm (le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀]))
          (iSup_le fun n => by by_cases h : t ∈ s n <;> simp [h])
      · rw [Set.indicator_of_notMem ht]
        have h0 : ∀ n, t ∉ s n := fun n hn => ht (Set.mem_iUnion.mpr ⟨n, hn⟩)
        simp [h0]
    rw [hind, lintegral_iSup (fun n => hgm.indicator measurableSet_Ioc)
      (fun m n hmn t => Set.indicator_le_indicator_of_subset (hmono hmn) (fun _ => zero_le) t)]
    refine iSup_congr fun n => lintegral_indicator measurableSet_Ioc g
  rw [← hunion, hsup_eq]
  have hval : ∀ n : ℕ, ∫⁻ t in s n, ENNReal.ofReal (β * t ^ (-(β + 1))) =
      ENNReal.ofReal (a ^ (-β) - (a + (n : ℝ) + 1) ^ (-β)) := fun n =>
    hftc _ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simp_rw [hval]
  apply le_antisymm
  · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
    have hnn : 0 ≤ (a + (n : ℝ) + 1) ^ (-β) := Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) _
    linarith
  · have htend0 : Tendsto (fun n : ℕ => (a + (n : ℝ) + 1) ^ (-β)) atTop (nhds 0) := by
      have hinv : Tendsto (fun n : ℕ => (a + (n : ℝ) + 1)⁻¹) atTop (nhds 0) := by
        have hlin : Tendsto (fun n : ℕ => a + (n : ℝ) + 1) atTop atTop :=
          Filter.tendsto_atTop_mono (fun n : ℕ => by linarith : ∀ n : ℕ, (n : ℝ) ≤ a + (n : ℝ) + 1)
            (tendsto_natCast_atTop_atTop (R := ℝ))
        exact tendsto_inv_atTop_zero.comp hlin
      have hrew : (fun n : ℕ => (a + (n : ℝ) + 1) ^ (-β)) = fun n : ℕ => ((a + (n : ℝ) + 1)⁻¹) ^ β :=
        funext fun n : ℕ => by
          have hnn : 0 ≤ a + (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          rw [Real.rpow_neg hnn, Real.inv_rpow hnn]
      rw [hrew]
      have hcont0 : ContinuousAt (fun u : ℝ => u ^ β) 0 :=
        Real.continuousAt_rpow_const 0 β (Or.inr (le_of_lt hβ))
      simpa [Function.comp_def, Real.zero_rpow (ne_of_gt hβ)] using hcont0.tendsto.comp hinv
    have hsub_tend : Tendsto (fun n : ℕ => ENNReal.ofReal (a ^ (-β) - (a + (n : ℝ) + 1) ^ (-β)))
        atTop (nhds (ENNReal.ofReal (a ^ (-β)))) := by
      have h1 : Tendsto (fun n : ℕ => a ^ (-β) - (a + (n : ℝ) + 1) ^ (-β)) atTop (nhds (a ^ (-β))) := by
        simpa using tendsto_const_nhds.sub htend0
      exact (ENNReal.continuous_ofReal.tendsto _).comp h1
    exact le_of_tendsto hsub_tend
      (Eventually.of_forall fun n =>
        le_iSup (fun k : ℕ => ENNReal.ofReal (a ^ (-β) - (a + (k : ℝ) + 1) ^ (-β))) n)

/-! ## Section 2: Layer-Cake Cavalieri Formula & Truncation Split Tonelli Identities -/

/-- **Layer-Cake Cavalieri Formula (100% from scratch via Tonelli)**:
    For every measurable `f : X → ℝ` on a `σ`-finite measure space `(X, μ)` and `p > 0`:
    `∫⁻ x, ENNReal.ofReal (|f x|^p) ∂μ = ∫⁻ t in Ioi 0, ENNReal.ofReal (p * t^(p-1)) * distrib μ f t`. -/
theorem layer_cake_lintegral {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {f : X → ℝ} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    lpEnergy μ p f =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) * distrib μ f t := by
  let S : Set (X × ℝ) := {q | 0 < q.2 ∧ q.2 < |f q.1|}
  have hSm : MeasurableSet S :=
    (measurableSet_lt (measurable_const : Measurable fun _ : X × ℝ => (0 : ℝ)) measurable_snd).inter
      (measurableSet_lt measurable_snd (hf.abs.comp measurable_fst))
  let F : X → ℝ → ENNReal := fun x t =>
    S.indicator (fun q => ENNReal.ofReal (p * q.2 ^ (p - 1))) (x, t)
  have hFm : Measurable (Function.uncurry F) :=
    (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (measurable_snd.pow_const (p - 1)))).indicator hSm
  have hswap := MeasureTheory.lintegral_lintegral_swap (μ := μ) (ν := (volume : Measure ℝ))
    (hFm.aemeasurable : AEMeasurable (Function.uncurry F) (μ.prod volume))
  have hlhs : ∫⁻ x, ∫⁻ t, F x t ∂volume ∂μ = lpEnergy μ p f := by
    unfold lpEnergy
    refine lintegral_congr fun x => ?_
    have hind : (fun t : ℝ => F x t) = (Set.Ioo (0 : ℝ) |f x|).indicator (fun t => ENNReal.ofReal (p * t ^ (p - 1))) := by
      funext t; by_cases ht : 0 < t ∧ t < |f x| <;> simp [F, S, ht]
    rw [hind, lintegral_indicator measurableSet_Ioo, lintegral_rpow_Ioo hp (abs_nonneg (f x))]
  have hrhs : ∫⁻ t, ∫⁻ x, F x t ∂μ ∂volume =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) * distrib μ f t := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t => ?_
    by_cases ht : 0 < t
    · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
      have hind : (fun x : X => F x t) = {x | t < |f x|}.indicator (fun _ => ENNReal.ofReal (p * t ^ (p - 1))) := by
        funext x; by_cases hx : t < |f x| <;> simp [F, S, ht, hx]
      rw [hind, lintegral_indicator (measurableSet_lt measurable_const hf.abs), setLIntegral_const]
      rfl
    · have ht' : t ∉ Set.Ioi (0 : ℝ) := ht
      rw [Set.indicator_of_notMem ht']
      have h0 : (fun x : X => F x t) = fun _ => 0 := funext fun x => by simp [F, S, ht]
      rw [h0, lintegral_zero]
  rw [← hlhs, hswap, hrhs]

/-- Upper threshold truncation `f^s(x) = f(x)` if `|f(x)| > s`, else `0`. -/
noncomputable def truncHigh (s : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  if s < |f x| then f x else 0

/-- Lower threshold truncation `f_s(x) = f(x)` if `|f(x)| ≤ s`, else `0`. -/
noncomputable def truncLow (s : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  if s < |f x| then 0 else f x

lemma truncHigh_add_truncLow (s : ℝ) (f : X → ℝ) :
    truncHigh s f + truncLow s f = f := by
  funext x; dsimp only [Pi.add_apply, truncHigh, truncLow]; split_ifs <;> ring

lemma measurable_truncHigh {X : Type*} [MeasurableSpace X] (s : ℝ) {f : X → ℝ} (hf : Measurable f) :
    Measurable (truncHigh s f) :=
  hf.ite (measurableSet_lt measurable_const hf.abs) measurable_const

lemma measurable_truncLow {X : Type*} [MeasurableSpace X] (s : ℝ) {f : X → ℝ} (hf : Measurable f) :
    Measurable (truncLow s f) :=
  measurable_const.ite (measurableSet_lt measurable_const hf.abs) hf

lemma abs_truncLow_le (s : ℝ) (hs : 0 ≤ s) (f : X → ℝ) (x : X) : |truncLow s f x| ≤ s := by
  unfold truncLow
  split_ifs with h
  · simpa using hs
  · linarith

/-- Exact Tonelli tail integral of the upper truncation (`0 < p₀ < p`, `γ > 0`). -/
theorem lintegral_truncHigh_tail {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {f : X → ℝ} (hf : Measurable f) {p₀ p γ : ℝ} (hp₀ : 0 < p₀) (hp : p₀ < p) (hγ : 0 < γ) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - p₀ - 1)) * lpEnergy μ p₀ (truncHigh (γ * t) f) =
      ENNReal.ofReal (p / ((p - p₀) * γ ^ (p - p₀))) * lpEnergy μ p f := by
  have hpp : 0 < p - p₀ := sub_pos.mpr hp
  have hp_pos : 0 < p := lt_trans hp₀ hp
  let S : Set (X × ℝ) := {q | 0 < q.2 ∧ γ * q.2 < |f q.1|}
  have hSm : MeasurableSet S :=
    (measurableSet_lt (measurable_const : Measurable fun _ : X × ℝ => (0 : ℝ)) measurable_snd).inter
      (measurableSet_lt (measurable_const.mul measurable_snd) (hf.abs.comp measurable_fst))
  let G : X → ℝ → ENNReal := fun x t =>
    S.indicator (fun q => ENNReal.ofReal (p * q.2 ^ (p - p₀ - 1) * |f q.1| ^ p₀)) (x, t)
  have hGm : Measurable (Function.uncurry G) :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (measurable_snd.pow_const (p - p₀ - 1))).mul
        ((hf.abs.comp measurable_fst).pow_const p₀))).indicator hSm
  have hswap := MeasureTheory.lintegral_lintegral_swap (μ := μ) (ν := (volume : Measure ℝ))
    (hGm.aemeasurable : AEMeasurable (Function.uncurry G) (μ.prod volume))
  have hlhs : ∫⁻ t, ∫⁻ x, G x t ∂μ ∂volume =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - p₀ - 1)) * lpEnergy μ p₀ (truncHigh (γ * t) f) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t => ?_
    by_cases ht : 0 < t
    · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
      unfold lpEnergy
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x => ?_
      by_cases hx : γ * t < |f x|
      · have hmem : (x, t) ∈ S := ⟨ht, hx⟩
        dsimp only [G]
        rw [Set.indicator_of_mem hmem]
        simp only [truncHigh, hx, ↓reduceIte]
        rw [ENNReal.ofReal_mul (mul_nonneg (le_of_lt hp_pos) (Real.rpow_nonneg (le_of_lt ht) _))]
      · have hnot : (x, t) ∉ S := fun h => hx h.2
        dsimp only [G]
        rw [Set.indicator_of_notMem hnot]
        simp only [truncHigh, hx, ↓reduceIte, abs_zero, Real.zero_rpow (ne_of_gt hp₀),
          ENNReal.ofReal_zero, mul_zero]
    · have ht' : t ∉ Set.Ioi (0 : ℝ) := ht
      rw [Set.indicator_of_notMem ht']
      have h0 : (fun x : X => G x t) = fun _ => 0 := funext fun x => by simp [G, S, ht]
      rw [h0, lintegral_zero]
  have hrhs : ∫⁻ x, ∫⁻ t, G x t ∂volume ∂μ =
      ENNReal.ofReal (p / ((p - p₀) * γ ^ (p - p₀))) * lpEnergy μ p f := by
    unfold lpEnergy
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    have hcoeff : p / ((p - p₀) * γ ^ (p - p₀)) * |f x| ^ p =
        (p / (p - p₀)) * ((|f x| / γ) ^ (p - p₀)) * |f x| ^ p₀ := by
      rcases eq_or_lt_of_le (abs_nonneg (f x)) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), zero_div, Real.zero_rpow (by linarith),
            Real.zero_rpow (ne_of_gt hp₀)]; ring
      · rw [Real.div_rpow (le_of_lt hpos) (le_of_lt hγ)]
        have hadd : |f x| ^ (p - p₀) * |f x| ^ p₀ = |f x| ^ p := by
          rw [← Real.rpow_add hpos]; congr 1; ring
        have hγ_ne : γ ^ (p - p₀) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hγ _)
        have hpp_ne : p - p₀ ≠ 0 := by linarith
        calc p / ((p - p₀) * γ ^ (p - p₀)) * |f x| ^ p
            = p / ((p - p₀) * γ ^ (p - p₀)) * (|f x| ^ (p - p₀) * |f x| ^ p₀) := by rw [hadd]
          _ = p / (p - p₀) * (|f x| ^ (p - p₀) / γ ^ (p - p₀)) * |f x| ^ p₀ := by
              field_simp [hγ_ne, hpp_ne]
    have hind : (fun t : ℝ => G x t) =
        (Set.Ioo (0 : ℝ) (|f x| / γ)).indicator
          (fun t => ENNReal.ofReal ((p / (p - p₀)) * |f x| ^ p₀) * ENNReal.ofReal ((p - p₀) * t ^ (p - p₀ - 1))) := by
      funext t
      have hiff : (0 < t ∧ γ * t < |f x|) ↔ t ∈ Set.Ioo (0 : ℝ) (|f x| / γ) := by
        simp only [Set.mem_Ioo, lt_div_iff₀' hγ]
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) (|f x| / γ)
      · have hmem : (x, t) ∈ S := hiff.mpr ht
        dsimp only [G]
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem hmem]
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (p / (p - p₀)) * |f x| ^ p₀)]
        congr 1; field_simp [ne_of_gt hpp]
      · have hnot : (x, t) ∉ S := fun h => ht (hiff.mp h)
        dsimp only [G]
        rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnot]
    rw [hind, lintegral_indicator measurableSet_Ioo,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_rpow_Ioo (by linarith : 0 < p - p₀) (div_nonneg (abs_nonneg _) (le_of_lt hγ)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (p / (p - p₀)) * |f x| ^ p₀),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ p / ((p - p₀) * γ ^ (p - p₀)))]
    congr 1; linarith
  rw [← hlhs, ← hswap, hrhs]

/-- Exact Tonelli tail integral of the lower truncation (`0 < p < p₁`, `γ > 0`). -/
theorem lintegral_truncLow_tail {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {f : X → ℝ} (hf : Measurable f) {p p₁ γ : ℝ} (hp : 0 < p) (hp₁ : p < p₁) (hγ : 0 < γ) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - p₁ - 1)) * lpEnergy μ p₁ (truncLow (γ * t) f) =
      ENNReal.ofReal (p / ((p₁ - p) * γ ^ (p - p₁))) * lpEnergy μ p f := by
  have hpp : 0 < p₁ - p := sub_pos.mpr hp₁
  let S : Set (X × ℝ) := {q | 0 < q.2 ∧ |f q.1| ≤ γ * q.2}
  have hSm : MeasurableSet S :=
    (measurableSet_lt (measurable_const : Measurable fun _ : X × ℝ => (0 : ℝ)) measurable_snd).inter
      (measurableSet_le (hf.abs.comp measurable_fst) (measurable_const.mul measurable_snd))
  let G : X → ℝ → ENNReal := fun x t =>
    S.indicator (fun q => ENNReal.ofReal (p * q.2 ^ (p - p₁ - 1) * |f q.1| ^ p₁)) (x, t)
  have hGm : Measurable (Function.uncurry G) :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (measurable_snd.pow_const (p - p₁ - 1))).mul
        ((hf.abs.comp measurable_fst).pow_const p₁))).indicator hSm
  have hswap := MeasureTheory.lintegral_lintegral_swap (μ := μ) (ν := (volume : Measure ℝ))
    (hGm.aemeasurable : AEMeasurable (Function.uncurry G) (μ.prod volume))
  have hlhs : ∫⁻ t, ∫⁻ x, G x t ∂μ ∂volume =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - p₁ - 1)) * lpEnergy μ p₁ (truncLow (γ * t) f) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t => ?_
    by_cases ht : 0 < t
    · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
      unfold lpEnergy
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x => ?_
      by_cases hx : γ * t < |f x|
      · have hnot : (x, t) ∉ S := fun h => not_le_of_gt hx h.2
        dsimp only [G]
        rw [Set.indicator_of_notMem hnot]
        simp only [truncLow, hx, ↓reduceIte, abs_zero, Real.zero_rpow (by linarith : p₁ ≠ 0),
          ENNReal.ofReal_zero, mul_zero]
      · have hmem : (x, t) ∈ S := ⟨ht, not_lt.mp hx⟩
        dsimp only [G]
        rw [Set.indicator_of_mem hmem]
        simp only [truncLow, hx, ↓reduceIte]
        rw [ENNReal.ofReal_mul (mul_nonneg (le_of_lt hp) (Real.rpow_nonneg (le_of_lt ht) _))]
    · have ht' : t ∉ Set.Ioi (0 : ℝ) := ht
      rw [Set.indicator_of_notMem ht']
      have h0 : (fun x : X => G x t) = fun _ => 0 := funext fun x => by simp [G, S, ht]
      rw [h0, lintegral_zero]
  have hrhs : ∫⁻ x, ∫⁻ t, G x t ∂volume ∂μ =
      ENNReal.ofReal (p / ((p₁ - p) * γ ^ (p - p₁))) * lpEnergy μ p f := by
    unfold lpEnergy
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rcases eq_or_lt_of_le (abs_nonneg (f x)) with h0 | hpos
    · have hG0 : (fun t : ℝ => G x t) = fun _ => 0 := funext fun t => by
        by_cases hm : (x, t) ∈ S
        · simp [G, Set.indicator_of_mem hm, ← h0, Real.zero_rpow (by linarith : p₁ ≠ 0)]
        · simp [G, Set.indicator_of_notMem hm]
      rw [hG0, lintegral_zero, ← h0, Real.zero_rpow (ne_of_gt hp), ENNReal.ofReal_zero, mul_zero]
    · have hax_pos : 0 < |f x| / γ := div_pos hpos hγ
      have hae : (Set.Ici (|f x| / γ) : Set ℝ) =ᵐ[volume] Set.Ioi (|f x| / γ) :=
        MeasureTheory.Ioi_ae_eq_Ici.symm
      have hind : (fun t : ℝ => G x t) =
          (Set.Ici (|f x| / γ)).indicator
            (fun t => ENNReal.ofReal ((p / (p₁ - p)) * |f x| ^ p₁) *
              ENNReal.ofReal ((p₁ - p) * t ^ (-((p₁ - p) + 1)))) := by
        funext t
        have hiff : (0 < t ∧ |f x| ≤ γ * t) ↔ t ∈ Set.Ici (|f x| / γ) := by
          simp only [Set.mem_Ici, div_le_iff₀' hγ]
          exact ⟨fun h => h.2, fun h => ⟨by nlinarith, h⟩⟩
        by_cases ht : t ∈ Set.Ici (|f x| / γ)
        · have hmem : (x, t) ∈ S := hiff.mpr ht
          dsimp only [G]
          rw [Set.indicator_of_mem ht, Set.indicator_of_mem hmem]
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (p / (p₁ - p)) * |f x| ^ p₁)]
          congr 1
          have hexp : -((p₁ - p) + 1) = p - p₁ - 1 := by ring
          rw [hexp]; field_simp [ne_of_gt hpp]
        · have hnot : (x, t) ∉ S := fun h => ht (hiff.mp h)
          dsimp only [G]
          rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnot]
      rw [hind, lintegral_indicator measurableSet_Ici, setLIntegral_congr hae,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_rpow_Ioi (by linarith : 0 < p₁ - p) hax_pos,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (p / (p₁ - p)) * |f x| ^ p₁),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ p / ((p₁ - p) * γ ^ (p - p₁)))]
      congr 1
      have hsub : -(p₁ - p) = p - p₁ := by ring
      rw [hsub, Real.div_rpow (le_of_lt hpos) (le_of_lt hγ)]
      have hadd : |f x| ^ (p - p₁) * |f x| ^ p₁ = |f x| ^ p := by
        rw [← Real.rpow_add hpos]; congr 1; ring
      have hγ_ne : γ ^ (p - p₁) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hγ _)
      have hpp_ne : p₁ - p ≠ 0 := by linarith
      calc (p / (p₁ - p)) * |f x| ^ p₁ * (|f x| ^ (p - p₁) / γ ^ (p - p₁))
          = (p / ((p₁ - p) * γ ^ (p - p₁))) * (|f x| ^ (p - p₁) * |f x| ^ p₁) := by
            field_simp [hγ_ne, hpp_ne]
        _ = p / ((p₁ - p) * γ ^ (p - p₁)) * |f x| ^ p := by rw [hadd]
  rw [← hlhs, ← hswap, hrhs]

/-! ## Section 3: Marcinkiewicz Interpolation — Weak-`(p₀, p₀)` + Strong-`(∞, ∞)` (1939) -/

/-- **Marcinkiewicz Interpolation Theorem (1939), Weak-`(p₀, p₀)` + Strong-`(∞, ∞)` Case**
    (proved 100% from scratch on arbitrary `σ`-finite measure spaces):
    If `T` is quasi-sublinear (constant `K > 0`), weak-type `(p₀, p₀)` (constant `C₀ > 0`), and
    strong-type `(∞, ∞)` (constant `C_inf > 0`), then for every `p > p₀`, `T` is strong-type `(p, p)`
    with explicit sharp bound:
    `∫⁻ |T f|^p dν ≤ ((p / (p - p₀)) * (2 K)^p * C₀^{p₀} * C_inf^{p - p₀}) * ∫⁻ |f|^p dμ`. -/
theorem marcinkiewicz_weak_inf {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    {T : (X → ℝ) → (Y → ℝ)} {K p₀ p C₀ Cinf : ℝ}
    (hp₀ : 0 < p₀) (hp : p₀ < p) (hC₀ : 0 < C₀) (hCinf : 0 < Cinf)
    (hmeas : ∀ f, Measurable f → Measurable (T f))
    (hT : IsQuasiSublinear K T)
    (hweak : IsWeakType μ ν T p₀ C₀)
    (hinf : IsStrongTypeInf T Cinf) :
    IsStrongType μ ν T p
      (((p / (p - p₀)) ^ (1 / p)) * (2 * K) * (C₀ ^ (p₀ / p)) * (Cinf ^ (1 - p₀ / p))) := by
  have hp_pos : 0 < p := lt_trans hp₀ hp
  have hK_pos : 0 < K := hT.1
  have hconst_pow : (((p / (p - p₀)) ^ (1 / p)) * (2 * K) * (C₀ ^ (p₀ / p)) * (Cinf ^ (1 - p₀ / p))) ^ p =
      (p / (p - p₀)) * (2 * K) ^ p * C₀ ^ p₀ * Cinf ^ (p - p₀) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (le_of_lt hC₀),
        ← Real.rpow_mul (le_of_lt hCinf)]
    have h1 : (1 / p) * p = 1 := one_div_mul_cancel (ne_of_gt hp_pos)
    have h2 : (p₀ / p) * p = p₀ := div_mul_cancel₀ p₀ (ne_of_gt hp_pos)
    have h3 : (1 - p₀ / p) * p = p - p₀ := by field_simp [ne_of_gt hp_pos]
    rw [h1, h2, h3, Real.rpow_one]
  refine ⟨by positivity, fun f hf => ?_⟩
  rw [hconst_pow, layer_cake_lintegral ν (hmeas f hf) hp_pos]
  let γ : ℝ := 1 / (2 * K * Cinf)
  have hγ_pos : 0 < γ := by positivity
  -- Pointwise distribution bound for every `t > 0`: `distrib ν (T f) t ≤ ((2 K C₀)/t)^{p₀} lpEnergy μ p₀ (truncHigh (γ t) f)`!
  have hdist_le : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (p * t ^ (p - 1)) * distrib ν (T f) t ≤
      ENNReal.ofReal ((2 * K * C₀) ^ p₀) *
        (ENNReal.ofReal (p * t ^ (p - p₀ - 1)) * lpEnergy μ p₀ (truncHigh (γ * t) f)) := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hsplit_f : f = truncHigh (γ * t) f + truncLow (γ * t) f := (truncHigh_add_truncLow (γ * t) f).symm
    have hsub := distrib_quasi_sublinear ν hT (truncHigh (γ * t) f) (truncLow (γ * t) f) (t := t)
    rw [← hsplit_f] at hsub
    -- Show `distrib ν (T (truncLow (γ t) f)) (t / (2 K)) = 0`!
    have hlow_zero : distrib ν (T (truncLow (γ * t) f)) (t / (2 * K)) = 0 := by
      unfold distrib
      have hempty : {y | t / (2 * K) < |T (truncLow (γ * t) f) y|} = ∅ := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have hbd := hinf.2 (truncLow (γ * t) f) (measurable_truncLow (γ * t) hf) (γ * t) (by positivity)
          (abs_truncLow_le (γ * t) (by positivity) f) y
        have heq : Cinf * (γ * t) = t / (2 * K) := by
          dsimp only [γ]; field_simp [ne_of_gt hK_pos, ne_of_gt hCinf]
        linarith
      rw [hempty, measure_empty]
    rw [hlow_zero, add_zero] at hsub
    have hwk := hweak.2 (truncHigh (γ * t) f) (measurable_truncHigh (γ * t) hf) (t / (2 * K)) (by positivity)
    have hdiv_eq : C₀ / (t / (2 * K)) = (2 * K * C₀) / t := by
      field_simp [ne_of_gt hK_pos, ne_of_gt ht_pos]
    rw [hdiv_eq] at hwk
    have hcomb := le_trans hsub hwk
    calc ENNReal.ofReal (p * t ^ (p - 1)) * distrib ν (T f) t
        ≤ ENNReal.ofReal (p * t ^ (p - 1)) *
            (ENNReal.ofReal (((2 * K * C₀) / t) ^ p₀) * lpEnergy μ p₀ (truncHigh (γ * t) f)) :=
          mul_le_mul_of_nonneg_left hcomb zero_le
      _ = (ENNReal.ofReal (p * t ^ (p - 1)) * ENNReal.ofReal (((2 * K * C₀) / t) ^ p₀)) *
            lpEnergy μ p₀ (truncHigh (γ * t) f) := by rw [← mul_assoc]
      _ = ENNReal.ofReal ((2 * K * C₀) ^ p₀) *
            (ENNReal.ofReal (p * t ^ (p - p₀ - 1)) * lpEnergy μ p₀ (truncHigh (γ * t) f)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ p * t ^ (p - 1)),
              ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * K * C₀) ^ p₀)]
          congr 2
          rw [Real.div_rpow (by positivity) (le_of_lt ht_pos)]
          have htpow : t ^ (p - 1) / t ^ p₀ = t ^ (p - p₀ - 1) := by
            rw [← Real.rpow_sub ht_pos]; congr 1; ring
          calc p * t ^ (p - 1) * ((2 * K * C₀) ^ p₀ / t ^ p₀)
              = (2 * K * C₀) ^ p₀ * (p * (t ^ (p - 1) / t ^ p₀)) := by ring
            _ = (2 * K * C₀) ^ p₀ * (p * t ^ (p - p₀ - 1)) := by rw [htpow]
  calc ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) * distrib ν (T f) t
      ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((2 * K * C₀) ^ p₀) *
          (ENNReal.ofReal (p * t ^ (p - p₀ - 1)) * lpEnergy μ p₀ (truncHigh (γ * t) f)) :=
        setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hdist_le)
    _ = ENNReal.ofReal ((2 * K * C₀) ^ p₀) *
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - p₀ - 1)) * lpEnergy μ p₀ (truncHigh (γ * t) f) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((2 * K * C₀) ^ p₀) *
          (ENNReal.ofReal (p / ((p - p₀) * γ ^ (p - p₀))) * lpEnergy μ p f) := by
        rw [lintegral_truncHigh_tail μ hf hp₀ hp hγ_pos]
    _ = ENNReal.ofReal ((p / (p - p₀)) * (2 * K) ^ p * C₀ ^ p₀ * Cinf ^ (p - p₀)) * lpEnergy μ p f := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hγpow : (γ ^ (p - p₀))⁻¹ = (2 * K) ^ (p - p₀) * Cinf ^ (p - p₀) := by
          dsimp only [γ]
          rw [one_div, Real.inv_rpow (by positivity), inv_inv, Real.mul_rpow (by positivity) (le_of_lt hCinf)]
        have h2K : (2 * K) ^ p₀ * (2 * K) ^ (p - p₀) = (2 * K) ^ p := by
          rw [← Real.rpow_add (by positivity : 0 < 2 * K)]; congr 1; ring
        rw [Real.mul_rpow (by positivity) (le_of_lt hC₀)]
        calc (2 * K) ^ p₀ * C₀ ^ p₀ * (p / ((p - p₀) * γ ^ (p - p₀)))
            = (p / (p - p₀)) * ((2 * K) ^ p₀ * (γ ^ (p - p₀))⁻¹) * C₀ ^ p₀ := by
                rw [div_mul_eq_div_div, div_eq_mul_inv (p / (p - p₀))]; ring
          _ = (p / (p - p₀)) * ((2 * K) ^ p₀ * ((2 * K) ^ (p - p₀) * Cinf ^ (p - p₀))) * C₀ ^ p₀ := by rw [hγpow]
          _ = (p / (p - p₀)) * ((2 * K) ^ p₀ * (2 * K) ^ (p - p₀)) * C₀ ^ p₀ * Cinf ^ (p - p₀) := by ring
          _ = (p / (p - p₀)) * (2 * K) ^ p * C₀ ^ p₀ * Cinf ^ (p - p₀) := by rw [h2K]

/-- Classic `p₀ = 1`, `p₁ = ∞` Marcinkiewicz Corollary for every `1 < p < ∞`. -/
theorem marcinkiewicz_weak_one_inf {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    {T : (X → ℝ) → (Y → ℝ)} {K p C₁ Cinf : ℝ}
    (hp : 1 < p) (hC₁ : 0 < C₁) (hCinf : 0 < Cinf)
    (hmeas : ∀ f, Measurable f → Measurable (T f))
    (hT : IsQuasiSublinear K T)
    (hweak1 : IsWeakType μ ν T 1 C₁)
    (hinf : IsStrongTypeInf T Cinf) :
    IsStrongType μ ν T p
      (((p / (p - 1)) ^ (1 / p)) * (2 * K) * (C₁ ^ (1 / p)) * (Cinf ^ (1 - 1 / p))) :=
  marcinkiewicz_weak_inf (p₀ := 1) zero_lt_one hp hC₁ hCinf hmeas hT hweak1 hinf

/-! ## Section 4: Marcinkiewicz Interpolation — General Weak-`(p₀, p₀)` + Weak-`(p₁, p₁)` (1939) -/

/-- **General Marcinkiewicz Interpolation (Arbitrary Cutoff Scale `γ > 0`)**:
    For ANY `0 < p₀ < p < p₁`, any quasi-sublinear `T` satisfying weak-`(p₀, p₀)` (constant `C₀ > 0`)
    and weak-`(p₁, p₁)` (constant `C₁ > 0`), and any scale `γ > 0`:
    `∫⁻ |T f|^p dν ≤ ((p / (p - p₀)) * (2 K C₀)^{p₀} / γ^{p - p₀} + (p / (p₁ - p)) * (2 K C₁)^{p₁} / γ^{p - p₁}) * ∫⁻ |f|^p dμ`. -/
theorem marcinkiewicz_general_scale {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    {T : (X → ℝ) → (Y → ℝ)} {K p₀ p p₁ C₀ C₁ γ : ℝ}
    (hp₀ : 0 < p₀) (hp : p₀ < p) (hp₁ : p < p₁) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hγ : 0 < γ)
    (hmeas : ∀ f, Measurable f → Measurable (T f))
    (hT : IsQuasiSublinear K T)
    (hweak0 : IsWeakType μ ν T p₀ C₀)
    (hweak1 : IsWeakType μ ν T p₁ C₁)
    {f : X → ℝ} (hf : Measurable f) :
    lpEnergy ν p (T f) ≤
      ENNReal.ofReal ((p / ((p - p₀) * γ ^ (p - p₀))) * (2 * K * C₀) ^ p₀ +
        (p / ((p₁ - p) * γ ^ (p - p₁))) * (2 * K * C₁) ^ p₁) * lpEnergy μ p f := by
  have hp_pos : 0 < p := lt_trans hp₀ hp
  have hK_pos : 0 < K := hT.1
  rw [layer_cake_lintegral ν (hmeas f hf) hp_pos]
  let A : ℝ → ENNReal := fun t =>
    ENNReal.ofReal ((2 * K * C₀) ^ p₀) *
      (ENNReal.ofReal (p * t ^ (p - p₀ - 1)) * lpEnergy μ p₀ (truncHigh (γ * t) f))
  let B : ℝ → ENNReal := fun t =>
    ENNReal.ofReal ((2 * K * C₁) ^ p₁) *
      (ENNReal.ofReal (p * t ^ (p - p₁ - 1)) * lpEnergy μ p₁ (truncLow (γ * t) f))
  have hpoint : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (p * t ^ (p - 1)) * distrib ν (T f) t ≤ A t + B t := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hsplit_f : f = truncHigh (γ * t) f + truncLow (γ * t) f := (truncHigh_add_truncLow (γ * t) f).symm
    have hsub := distrib_quasi_sublinear ν hT (truncHigh (γ * t) f) (truncLow (γ * t) f) (t := t)
    rw [← hsplit_f] at hsub
    have hwk0 := hweak0.2 (truncHigh (γ * t) f) (measurable_truncHigh (γ * t) hf) (t / (2 * K)) (by positivity)
    have hwk1 := hweak1.2 (truncLow (γ * t) f) (measurable_truncLow (γ * t) hf) (t / (2 * K)) (by positivity)
    have hd0 : C₀ / (t / (2 * K)) = (2 * K * C₀) / t := by
      field_simp [ne_of_gt hK_pos, ne_of_gt ht_pos]
    have hd1 : C₁ / (t / (2 * K)) = (2 * K * C₁) / t := by
      field_simp [ne_of_gt hK_pos, ne_of_gt ht_pos]
    rw [hd0] at hwk0; rw [hd1] at hwk1
    have hterm0 : ENNReal.ofReal (p * t ^ (p - 1)) *
        (ENNReal.ofReal (((2 * K * C₀) / t) ^ p₀) * lpEnergy μ p₀ (truncHigh (γ * t) f)) = A t := by
      dsimp only [A]
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ p * t ^ (p - 1)),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * K * C₀) ^ p₀)]
      congr 2
      rw [Real.div_rpow (by positivity) (le_of_lt ht_pos)]
      have htpow : t ^ (p - 1) / t ^ p₀ = t ^ (p - p₀ - 1) := by
        rw [← Real.rpow_sub ht_pos]; congr 1; ring
      calc p * t ^ (p - 1) * ((2 * K * C₀) ^ p₀ / t ^ p₀)
          = (2 * K * C₀) ^ p₀ * (p * (t ^ (p - 1) / t ^ p₀)) := by ring
        _ = (2 * K * C₀) ^ p₀ * (p * t ^ (p - p₀ - 1)) := by rw [htpow]
    have hterm1 : ENNReal.ofReal (p * t ^ (p - 1)) *
        (ENNReal.ofReal (((2 * K * C₁) / t) ^ p₁) * lpEnergy μ p₁ (truncLow (γ * t) f)) = B t := by
      dsimp only [B]
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ p * t ^ (p - 1)),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * K * C₁) ^ p₁)]
      congr 2
      rw [Real.div_rpow (by positivity) (le_of_lt ht_pos)]
      have htpow : t ^ (p - 1) / t ^ p₁ = t ^ (p - p₁ - 1) := by
        rw [← Real.rpow_sub ht_pos]; congr 1; ring
      calc p * t ^ (p - 1) * ((2 * K * C₁) ^ p₁ / t ^ p₁)
          = (2 * K * C₁) ^ p₁ * (p * (t ^ (p - 1) / t ^ p₁)) := by ring
        _ = (2 * K * C₁) ^ p₁ * (p * t ^ (p - p₁ - 1)) := by rw [htpow]
    calc ENNReal.ofReal (p * t ^ (p - 1)) * distrib ν (T f) t
        ≤ ENNReal.ofReal (p * t ^ (p - 1)) *
            (distrib ν (T (truncHigh (γ * t) f)) (t / (2 * K)) +
             distrib ν (T (truncLow (γ * t) f)) (t / (2 * K))) :=
          mul_le_mul_of_nonneg_left hsub zero_le
      _ = ENNReal.ofReal (p * t ^ (p - 1)) * distrib ν (T (truncHigh (γ * t) f)) (t / (2 * K)) +
          ENNReal.ofReal (p * t ^ (p - 1)) * distrib ν (T (truncLow (γ * t) f)) (t / (2 * K)) :=
          mul_add _ _ _
      _ ≤ A t + B t := by
          rw [← hterm0, ← hterm1]
          exact add_le_add (mul_le_mul_of_nonneg_left hwk0 zero_le)
            (mul_le_mul_of_nonneg_left hwk1 zero_le)
  -- Measurability of `A` and `B` on `(0, ∞)` (via `lintegral_prod` / Tonelli)!
  have hAm : Measurable A := by
    have hS : MeasurableSet {q : ℝ × X | γ * q.1 < |f q.2|} :=
      measurableSet_lt (measurable_const.mul measurable_fst) (hf.abs.comp measurable_snd)
    have hG : Measurable (fun q : ℝ × X =>
        {r : ℝ × X | γ * r.1 < |f r.2|}.indicator (fun r => ENNReal.ofReal (|f r.2| ^ p₀)) q) :=
      (ENNReal.measurable_ofReal.comp ((hf.abs.comp measurable_snd).pow_const p₀)).indicator hS
    have hlp : Measurable (fun t : ℝ => lpEnergy μ p₀ (truncHigh (γ * t) f)) := by
      have heq : (fun t : ℝ => lpEnergy μ p₀ (truncHigh (γ * t) f)) =
          fun t => ∫⁻ x, {r : ℝ × X | γ * r.1 < |f r.2|}.indicator (fun r => ENNReal.ofReal (|f r.2| ^ p₀)) (t, x) ∂μ := by
        funext t; unfold lpEnergy; refine lintegral_congr fun x => ?_
        by_cases hx : γ * t < |f x| <;> simp [truncHigh, hx, Real.zero_rpow (ne_of_gt hp₀)]
      rw [heq]; exact hG.lintegral_prod_right'
    exact measurable_const.mul
      ((ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const (p - p₀ - 1)))).mul hlp)
  have hBm : Measurable B := by
    have hS : MeasurableSet {q : ℝ × X | |f q.2| ≤ γ * q.1} :=
      measurableSet_le (hf.abs.comp measurable_snd) (measurable_const.mul measurable_fst)
    have hG : Measurable (fun q : ℝ × X =>
        {r : ℝ × X | |f r.2| ≤ γ * r.1}.indicator (fun r => ENNReal.ofReal (|f r.2| ^ p₁)) q) :=
      (ENNReal.measurable_ofReal.comp ((hf.abs.comp measurable_snd).pow_const p₁)).indicator hS
    have hlp : Measurable (fun t : ℝ => lpEnergy μ p₁ (truncLow (γ * t) f)) := by
      have heq : (fun t : ℝ => lpEnergy μ p₁ (truncLow (γ * t) f)) =
          fun t => ∫⁻ x, {r : ℝ × X | |f r.2| ≤ γ * r.1}.indicator (fun r => ENNReal.ofReal (|f r.2| ^ p₁)) (t, x) ∂μ := by
        funext t; unfold lpEnergy; refine lintegral_congr fun x => ?_
        by_cases hx : γ * t < |f x|
        · simp [truncLow, hx, not_le_of_gt hx, Real.zero_rpow (by linarith : p₁ ≠ 0)]
        · simp [truncLow, hx, not_lt.mp hx]
      rw [heq]; exact hG.lintegral_prod_right'
    exact measurable_const.mul
      ((ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const (p - p₁ - 1)))).mul hlp)
  calc ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) * distrib ν (T f) t
      ≤ ∫⁻ t in Set.Ioi (0 : ℝ), (A t + B t) :=
        setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hpoint)
    _ = (∫⁻ t in Set.Ioi (0 : ℝ), A t) + (∫⁻ t in Set.Ioi (0 : ℝ), B t) :=
        lintegral_add_left hAm B
    _ = ENNReal.ofReal ((2 * K * C₀) ^ p₀) *
          (ENNReal.ofReal (p / ((p - p₀) * γ ^ (p - p₀))) * lpEnergy μ p f) +
        ENNReal.ofReal ((2 * K * C₁) ^ p₁) *
          (ENNReal.ofReal (p / ((p₁ - p) * γ ^ (p - p₁))) * lpEnergy μ p f) := by
        dsimp only [A, B]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_truncHigh_tail μ hf hp₀ hp hγ,
            lintegral_truncLow_tail μ hf hp_pos hp₁ hγ]
    _ = ENNReal.ofReal ((p / ((p - p₀) * γ ^ (p - p₀))) * (2 * K * C₀) ^ p₀ +
          (p / ((p₁ - p) * γ ^ (p - p₁))) * (2 * K * C₁) ^ p₁) * lpEnergy μ p f := by
        rw [← mul_assoc, ← mul_assoc, ← add_mul,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; ring

/-- **Full Marcinkiewicz Real Interpolation Theorem (1939), Optimal Constant Form**
    (proved 100% from scratch on arbitrary `σ`-finite measure spaces):
    If `0 < p₀ < p < p₁` and `T` is quasi-sublinear (constant `K > 0`), weak-type `(p₀, p₀)`
    (constant `C₀ > 0`), and weak-type `(p₁, p₁)` (constant `C₁ > 0`), let
    `θ = p₀ * (p₁ - p) / (p * (p₁ - p₀))` (so `1 / p = θ / p₀ + (1 - θ) / p₁`).
    Then `T` is strong-type `(p, p)` with explicit optimal interpolation constant:
    `2 * K * (p / (p - p₀) + p / (p₁ - p))^(1/p) * C₀^θ * C₁^(1 - θ)`. -/
theorem marcinkiewicz_general_optimal {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    {T : (X → ℝ) → (Y → ℝ)} {K p₀ p p₁ C₀ C₁ : ℝ}
    (hp₀ : 0 < p₀) (hp : p₀ < p) (hp₁ : p < p₁) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hmeas : ∀ f, Measurable f → Measurable (T f))
    (hT : IsQuasiSublinear K T)
    (hweak0 : IsWeakType μ ν T p₀ C₀)
    (hweak1 : IsWeakType μ ν T p₁ C₁) :
    let θ : ℝ := p₀ * (p₁ - p) / (p * (p₁ - p₀))
    (1 / p = θ / p₀ + (1 - θ) / p₁) ∧
    IsStrongType μ ν T p
      ((2 * K) * ((p / (p - p₀) + p / (p₁ - p)) ^ (1 / p)) * (C₀ ^ θ) * (C₁ ^ (1 - θ))) := by
  intro θ
  have hp_pos : 0 < p := lt_trans hp₀ hp
  have hp₁_pos : 0 < p₁ := lt_trans hp_pos hp₁
  have hK_pos : 0 < K := hT.1
  have h1mθ : 1 - θ = p₁ * (p - p₀) / (p * (p₁ - p₀)) := by
    dsimp only [θ]; field_simp [ne_of_gt hp_pos, show p₁ - p₀ ≠ 0 by linarith]; ring
  have hrecip : 1 / p = θ / p₀ + (1 - θ) / p₁ := by
    rw [h1mθ]; dsimp only [θ]
    field_simp [ne_of_gt hp₀, ne_of_gt hp_pos, ne_of_gt hp₁_pos, show p₁ - p₀ ≠ 0 by linarith]; ring
  refine ⟨hrecip, by positivity, fun f hf => ?_⟩
  -- Choose the optimal cutoff `γ = ((2 K C₀)^{p₀} / (2 K C₁)^{p₁})^{1 / (p₁ - p₀)}`!
  let γ : ℝ := ((2 * K * C₀) ^ p₀ / (2 * K * C₁) ^ p₁) ^ (1 / (p₁ - p₀))
  have hγ_pos : 0 < γ := by positivity
  have hscale := marcinkiewicz_general_scale hp₀ hp hp₁ hC₀ hC₁ hγ_pos hmeas hT hweak0 hweak1 hf
  -- Compute BOTH `γ^{-(p - p₀)} * (2 K C₀)^{p₀}` and `γ^{-(p - p₁)} * (2 K C₁)^{p₁}`:
  -- BOTH equal `(2 K)^p * C₀^{p θ} * C₁^{p (1 - θ)}`!
  have hA_eq : (2 * K * C₀) ^ p₀ / γ ^ (p - p₀) = (2 * K) ^ p * C₀ ^ (p * θ) * C₁ ^ (p * (1 - θ)) := by
    have hγp : γ ^ (p - p₀) =
        ((2 * K * C₀) ^ (p₀ * (p - p₀) / (p₁ - p₀))) / ((2 * K * C₁) ^ (p₁ * (p - p₀) / (p₁ - p₀))) := by
      dsimp only [γ]
      rw [← Real.rpow_mul (by positivity), Real.div_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      congr 2 <;> ring
    rw [hγp, div_div_eq_mul_div, mul_div_right_comm, ← Real.rpow_sub (by positivity : 0 < 2 * K * C₀)]
    have he0 : p₀ - p₀ * (p - p₀) / (p₁ - p₀) = p * θ := by
      dsimp only [θ]; field_simp [ne_of_gt hp_pos, show p₁ - p₀ ≠ 0 by linarith]; ring
    have he1 : p₁ * (p - p₀) / (p₁ - p₀) = p * (1 - θ) := by
      rw [h1mθ]; field_simp [ne_of_gt hp_pos, show p₁ - p₀ ≠ 0 by linarith]
    rw [he0, he1, Real.mul_rpow (by positivity) (le_of_lt hC₀), Real.mul_rpow (by positivity) (le_of_lt hC₁)]
    have h2K : (2 * K) ^ (p * θ) * (2 * K) ^ (p * (1 - θ)) = (2 * K) ^ p := by
      rw [← Real.rpow_add (by positivity : 0 < 2 * K)]; congr 1; ring
    calc (2 * K) ^ (p * θ) * C₀ ^ (p * θ) * ((2 * K) ^ (p * (1 - θ)) * C₁ ^ (p * (1 - θ)))
        = ((2 * K) ^ (p * θ) * (2 * K) ^ (p * (1 - θ))) * C₀ ^ (p * θ) * C₁ ^ (p * (1 - θ)) := by ring
      _ = (2 * K) ^ p * C₀ ^ (p * θ) * C₁ ^ (p * (1 - θ)) := by rw [h2K]
  have hB_eq : (2 * K * C₁) ^ p₁ / γ ^ (p - p₁) = (2 * K) ^ p * C₀ ^ (p * θ) * C₁ ^ (p * (1 - θ)) := by
    have hγp : γ ^ (p - p₁) =
        ((2 * K * C₀) ^ (p₀ * (p - p₁) / (p₁ - p₀))) / ((2 * K * C₁) ^ (p₁ * (p - p₁) / (p₁ - p₀))) := by
      dsimp only [γ]
      rw [← Real.rpow_mul (by positivity), Real.div_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      congr 2 <;> ring
    rw [hγp, div_div_eq_mul_div, ← Real.rpow_add (by positivity : 0 < 2 * K * C₁)]
    have hneg : ((2 * K * C₀) ^ (p₀ * (p - p₁) / (p₁ - p₀)))⁻¹ = (2 * K * C₀) ^ (p * θ) := by
      rw [← Real.rpow_neg (by positivity)]
      congr 1; dsimp only [θ]; field_simp [ne_of_gt hp_pos, show p₁ - p₀ ≠ 0 by linarith]; ring
    have he1 : p₁ + p₁ * (p - p₁) / (p₁ - p₀) = p * (1 - θ) := by
      rw [h1mθ]; field_simp [ne_of_gt hp_pos, show p₁ - p₀ ≠ 0 by linarith]; ring
    rw [he1, div_eq_mul_inv, hneg,
        Real.mul_rpow (by positivity) (le_of_lt hC₁), Real.mul_rpow (by positivity) (le_of_lt hC₀)]
    have h2K : (2 * K) ^ (p * (1 - θ)) * (2 * K) ^ (p * θ) = (2 * K) ^ p := by
      rw [← Real.rpow_add (by positivity : 0 < 2 * K)]; congr 1; ring
    calc (2 * K) ^ (p * (1 - θ)) * C₁ ^ (p * (1 - θ)) * ((2 * K) ^ (p * θ) * C₀ ^ (p * θ))
        = ((2 * K) ^ (p * (1 - θ)) * (2 * K) ^ (p * θ)) * C₀ ^ (p * θ) * C₁ ^ (p * (1 - θ)) := by ring
      _ = (2 * K) ^ p * C₀ ^ (p * θ) * C₁ ^ (p * (1 - θ)) := by rw [h2K]
  have hconst_eq : ((p / ((p - p₀) * γ ^ (p - p₀))) * (2 * K * C₀) ^ p₀ +
      (p / ((p₁ - p) * γ ^ (p - p₁))) * (2 * K * C₁) ^ p₁) =
      ((2 * K) * ((p / (p - p₀) + p / (p₁ - p)) ^ (1 / p)) * (C₀ ^ θ) * (C₁ ^ (1 - θ))) ^ p := by
    have hrhs : ((2 * K) * ((p / (p - p₀) + p / (p₁ - p)) ^ (1 / p)) * (C₀ ^ θ) * (C₁ ^ (1 - θ))) ^ p =
        (p / (p - p₀) + p / (p₁ - p)) * ((2 * K) ^ p * C₀ ^ (p * θ) * C₁ ^ (p * (1 - θ))) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (le_of_lt hC₀),
          ← Real.rpow_mul (le_of_lt hC₁), one_div_mul_cancel (ne_of_gt hp_pos), Real.rpow_one,
          mul_comm θ p, mul_comm (1 - θ) p]
      ring
    rw [hrhs]
    have h1 : (p / ((p - p₀) * γ ^ (p - p₀))) * (2 * K * C₀) ^ p₀ =
        (p / (p - p₀)) * ((2 * K * C₀) ^ p₀ / γ ^ (p - p₀)) := by
      rw [div_mul_eq_div_div]; ring
    have h2 : (p / ((p₁ - p) * γ ^ (p - p₁))) * (2 * K * C₁) ^ p₁ =
        (p / (p₁ - p)) * ((2 * K * C₁) ^ p₁ / γ ^ (p - p₁)) := by
      rw [div_mul_eq_div_div]; ring
    rw [h1, h2, hA_eq, hB_eq]; ring
  rwa [hconst_eq] at hscale

end MarcinkiewiczInterpolation
