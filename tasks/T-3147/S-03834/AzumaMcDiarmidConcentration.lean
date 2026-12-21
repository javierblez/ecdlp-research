import Mathlib

/-!
# Asymmetric Azuma–Hoeffding (1967) & McDiarmid's Bounded-Differences Inequality (1989)

A 100%-from-scratch Lean 4 + Mathlib formalization without invoking Mathlib's `Martingale`,
`Submartingale`, `condExp`, or concentration inequalities:

1. **Hoeffding's Sharp Asymmetric CGF Lemma (1963)** (`hoeffding_cgf_le`,
   `hoeffding_asymmetric_mgf_pointwise`): Pure-calculus proof via second logarithmic derivative
   `ψ''(h) = u(1 - u) ≤ 1/4` that `(1 - p) exp(-p h) + p exp((1 - p) h) ≤ exp(h² / 8)` for all
   `p ∈ [0, 1]` and `h : ℝ`.
2. **Asymmetric Azuma–Hoeffding Martingale Concentration (1967)** (`azuma_hoeffding_asymmetric`):
   On an arbitrary probability space `(Ω, m₀, μ)` with filtration `ℱ`, if a martingale `X` satisfies
   `A k ≤ X (k + 1) - X k ≤ A k + c k` for bounded `ℱ k`-measurable `A k` and `c k > 0`, then
   `P(X N - X 0 ≥ t) ≤ exp(-2 t² / ∑ c k²)` and `P(|X N - X 0| ≥ t) ≤ 2 exp(-2 t² / ∑ c k²)`.
3. **Symmetric Azuma–Hoeffding Martingale Concentration (1967)** (`azuma_hoeffding_symmetric`):
   For `|X (k + 1) - X k| ≤ c k`, `P(X N - X 0 ≥ t) ≤ exp(-t² / (2 ∑ c k²))` and
   `P(|X N - X 0| ≥ t) ≤ 2 exp(-t² / (2 ∑ c k²))`.
4. **Doob Exposure Martingale & McDiarmid's Bounded-Differences Inequality (1989)**
   (`doobExposure_isMartingale`, `mcdiarmid_inequality`): On any finite product probability space
   `∏_{i : Fin n} (α i, p i)`, any function `f` with coordinatewise bounded oscillation `c i > 0`
   satisfies the exact sharp McDiarmid tails `P(f(X) - E[f(X)] ≥ t) ≤ exp(-2 t² / ∑ c i²)` and
   `P(|f(X) - E[f(X)]| ≥ t) ≤ 2 exp(-2 t² / ∑ c i²)`.
-/

open MeasureTheory Filter Topology

namespace AzumaMcDiarmidConcentration

/-! ## Section 1: Hoeffding's Sharp Asymmetric Convexity & CGF Lemma (1963) -/

/-- **Hoeffding's Sharp CGF Bound (1963)**: For every `p ∈ [0, 1]` and every `h : ℝ`,
    `(1 - p) * exp (-p * h) + p * exp ((1 - p) * h) ≤ exp (h² / 8)`. -/
theorem hoeffding_cgf_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℝ) :
    (1 - p) * Real.exp (-p * h) + p * Real.exp ((1 - p) * h) ≤ Real.exp (h ^ 2 / 8) := by
  have hnonneg : ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 → ∀ x : ℝ, 0 ≤ x →
      (1 - q) * Real.exp (-q * x) + q * Real.exp ((1 - q) * x) ≤ Real.exp (x ^ 2 / 8) := by
    intro q hq0 hq1 x hx
    by_cases hq0' : q = 0
    · subst hq0'; simp only [sub_zero, one_mul, neg_zero, zero_mul, Real.exp_zero, add_zero]
      exact Real.one_le_exp (by positivity)
    by_cases hq1' : q = 1
    · subst hq1'; simp only [sub_self, zero_mul, one_mul, Real.exp_zero, zero_add]
      exact Real.one_le_exp (by positivity)
    have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq0')
    have h1q_pos : 0 < 1 - q := sub_pos.mpr (lt_of_le_of_ne hq1 hq1')
    let D : ℝ → ℝ := fun u => (1 - q) + q * Real.exp u
    have hD_pos : ∀ u, 0 < D u := fun u => by dsimp only [D]; positivity
    have hD_deriv : ∀ u, HasDerivAt D (q * Real.exp u) u := fun u => by
      dsimp only [D]
      convert (hasDerivAt_const u (1 - q)).add ((Real.hasDerivAt_exp u).const_mul q) using 1
      ring
    let ψ : ℝ → ℝ := fun u => -q * u + Real.log (D u)
    let ψ' : ℝ → ℝ := fun u => (1 - q) - (1 - q) / D u
    have hψ_deriv : ∀ u, HasDerivAt ψ (ψ' u) u := fun u => by
      dsimp only [ψ, ψ']
      have h1 : HasDerivAt (fun y : ℝ => -q * y) (-q) u := by
        simpa using (hasDerivAt_id u).const_mul (-q)
      have h2 := (hD_deriv u).log (ne_of_gt (hD_pos u))
      convert h1.add h2 using 1
      dsimp only [D]
      have hDne : (1 - q) + q * Real.exp u ≠ 0 := ne_of_gt (hD_pos u)
      field_simp [hDne]; ring
    have hψ'_deriv : ∀ u, HasDerivAt ψ' (((1 - q) * (q * Real.exp u)) / (D u) ^ 2) u := fun u => by
      dsimp only [ψ']
      have hdiv := (hasDerivAt_const u (1 - q)).div (hD_deriv u) (ne_of_gt (hD_pos u))
      convert (hasDerivAt_const u (1 - q)).sub hdiv using 1; ring
    have hψ''_le : ∀ u, ((1 - q) * (q * Real.exp u)) / (D u) ^ 2 ≤ 1 / 4 := fun u => by
      rw [div_le_iff₀ (sq_pos_of_pos (hD_pos u))]
      dsimp only [D]
      nlinarith [sq_nonneg ((1 - q) - q * Real.exp u)]
    let g : ℝ → ℝ := fun y => y / 4 - ψ' y
    have hg_deriv : ∀ y, HasDerivAt g (1 / 4 - ((1 - q) * (q * Real.exp y)) / (D y) ^ 2) y := fun y => by
      dsimp only [g]
      have hlin : HasDerivAt (fun z : ℝ => z / 4) (1 / 4) y := by
        simpa using (hasDerivAt_id y).div_const 4
      exact hlin.sub (hψ'_deriv y)
    have hg_mono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hg_deriv y).continuousAt.continuousWithinAt)
        (fun y _ => (hg_deriv y).differentiableAt.differentiableWithinAt)
        (fun y _ => by rw [(hg_deriv y).deriv]; linarith [hψ''_le y])
    have hg0 : g 0 = 0 := by simp [g, ψ', D]
    have hg_nn : ∀ y, 0 ≤ y → 0 ≤ g y := fun y hy => by
      rw [← hg0]; exact hg_mono (le_refl (0 : ℝ)) hy hy
    let F : ℝ → ℝ := fun y => y ^ 2 / 8 - ψ y
    have hF_deriv : ∀ y, HasDerivAt F (g y) y := fun y => by
      dsimp only [F, g]
      have hsq : HasDerivAt (fun z : ℝ => z ^ 2 / 8) (y / 4) y := by
        convert (hasDerivAt_pow 2 y).div_const 8 using 1; ring
      exact hsq.sub (hψ_deriv y)
    have hF_mono : MonotoneOn F (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hF_deriv y).continuousAt.continuousWithinAt)
        (fun y _ => (hF_deriv y).differentiableAt.differentiableWithinAt)
        (fun y hy => by rw [(hF_deriv y).deriv]; exact hg_nn y (le_of_lt (by simpa using hy)))
    have hF0 : F 0 = 0 := by simp [F, ψ, D]
    have hFx : 0 ≤ F x := by rw [← hF0]; exact hF_mono (le_refl (0 : ℝ)) hx hx
    have hψx : ψ x ≤ x ^ 2 / 8 := by dsimp only [F] at hFx; linarith
    have hlhs : (1 - q) * Real.exp (-q * x) + q * Real.exp ((1 - q) * x) = Real.exp (ψ x) := by
      dsimp only [ψ]
      rw [Real.exp_add, Real.exp_log (hD_pos x)]
      dsimp only [D]
      have he : Real.exp (-q * x) * Real.exp x = Real.exp ((1 - q) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← he]; ring
    rw [hlhs]
    exact Real.exp_le_exp.mpr hψx
  rcases le_or_gt 0 h with hge | hlt
  · exact hnonneg hp0 hp1 h hge
  · have h' := hnonneg (by linarith : 0 ≤ 1 - p) (by linarith : 1 - p ≤ 1) (-h) (by linarith)
    have h1 : 1 - (1 - p) = p := by ring
    have h2 : -(1 - p) * -h = (1 - p) * h := by ring
    have h3 : p * -h = -p * h := by ring
    have h4 : (-h) ^ 2 = h ^ 2 := by ring
    rw [h1, h2, h3, h4, add_comm] at h'
    exact h'

/-- Convexity of `exp` on `[a, a + c]` (`c > 0`): linear upper envelope on bounded intervals. -/
lemma exp_le_linear_on_interval (lam : ℝ) {a c y : ℝ} (hc : 0 < c)
    (hy1 : a ≤ y) (hy2 : y ≤ a + c) :
    Real.exp (lam * y) ≤
      (((a + c) / c) * Real.exp (lam * a) + (-a / c) * Real.exp (lam * (a + c))) +
      ((Real.exp (lam * (a + c)) - Real.exp (lam * a)) / c) * y := by
  let w₁ : ℝ := (a + c - y) / c
  let w₂ : ℝ := (y - a) / c
  have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) (le_of_lt hc)
  have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith) (le_of_lt hc)
  have hw : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [ne_of_gt hc]; ring
  have hcomb : w₁ * (lam * a) + w₂ * (lam * (a + c)) = lam * y := by
    dsimp only [w₁, w₂]; field_simp [ne_of_gt hc]; ring
  have hconv := convexOn_exp.2 (Set.mem_univ (lam * a)) (Set.mem_univ (lam * (a + c))) hw₁ hw₂ hw
  simp only [smul_eq_mul] at hconv
  rw [hcomb] at hconv
  have hrhs : w₁ * Real.exp (lam * a) + w₂ * Real.exp (lam * (a + c)) =
      (((a + c) / c) * Real.exp (lam * a) + (-a / c) * Real.exp (lam * (a + c))) +
      ((Real.exp (lam * (a + c)) - Real.exp (lam * a)) / c) * y := by
    dsimp only [w₁, w₂]; field_simp [ne_of_gt hc]; ring
  linarith

/-- Pointwise MGF bound for `[a, a + c]` containing `0`: sharp `exp(λ² c² / 8)` bound. -/
lemma hoeffding_asymmetric_mgf_pointwise (lam : ℝ) {a c : ℝ} (hc : 0 < c)
    (ha0 : a ≤ 0) (hac : 0 ≤ a + c) :
    ((a + c) / c) * Real.exp (lam * a) + (-a / c) * Real.exp (lam * (a + c)) ≤
      Real.exp (lam ^ 2 * c ^ 2 / 8) := by
  let p : ℝ := -a / c
  have hp0 : 0 ≤ p := div_nonneg (by linarith) (le_of_lt hc)
  have hp1 : p ≤ 1 := by dsimp only [p]; rw [div_le_iff₀ hc]; linarith
  have h := hoeffding_cgf_le hp0 hp1 (lam * c)
  have h1 : 1 - p = (a + c) / c := by dsimp only [p]; field_simp [ne_of_gt hc]; ring
  have h2 : -p * (lam * c) = lam * a := by dsimp only [p]; field_simp [ne_of_gt hc]
  have h3 : (1 - p) * (lam * c) = lam * (a + c) := by
    rw [h1]; field_simp [ne_of_gt hc]
  have h4 : (lam * c) ^ 2 / 8 = lam ^ 2 * c ^ 2 / 8 := by ring
  rwa [h2, h3, h1, h4] at h

/-! ## Section 2: Filtrations, Martingales & Asymmetric Azuma–Hoeffding (1967) -/

variable {Ω : Type*}

/-- A discrete-time filtration on `(Ω, m₀)`: an increasing sequence of sub-σ-algebras. -/
structure IsFiltration [m₀ : MeasurableSpace Ω] (ℱ : ℕ → MeasurableSpace Ω) : Prop where
  le_ambient : ∀ n, ℱ n ≤ m₀
  mono : Monotone ℱ

/-- Integral-characterized martingale on `(Ω, m₀, μ)` with respect to `ℱ`. -/
structure IsMartingale [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → ℝ) : Prop where
  filt : IsFiltration ℱ
  adapted : ∀ n, Measurable[ℱ n] (X n)
  integrable : ∀ n, Integrable (X n) μ
  mart : ∀ n (A : Set Ω), MeasurableSet[ℱ n] A →
    ∫ ω in A, X n ω ∂μ = ∫ ω in A, X (n + 1) ω ∂μ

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

/-- Conditional orthogonality: if `X` is a martingale and `g` is bounded and `ℱ k`-measurable,
    while `|X (k + 1) - X k| ≤ C`, then `∫ g * (X (k + 1) - X k) = 0`. -/
lemma integral_mul_martingale_diff_eq_zero [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (hX : IsMartingale μ ℱ X)
    (k : ℕ) {g : Ω → ℝ} (hg_meas : Measurable[ℱ k] g) {M C : ℝ} (hg_bdd : ∀ ω, |g ω| ≤ M)
    (hC : ∀ ω, |X (k + 1) ω - X k ω| ≤ C) :
    ∫ ω, g ω * (X (k + 1) ω - X k ω) ∂μ = 0 := by
  by_cases hne : Nonempty Ω
  · have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC (Classical.arbitrary Ω))
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hg_bdd (Classical.arbitrary Ω))
    let d : Ω → ℝ := fun ω => X (k + 1) ω - X k ω
    have hd_int : Integrable d μ := (hX.integrable (k + 1)).sub (hX.integrable k)
    have hgd_int : Integrable (fun ω => g ω * d ω) μ := by
      refine Integrable.of_bound
        ((hg_meas.mono (hX.filt.le_ambient k) le_rfl).mul
          (((hX.adapted (k + 1)).mono (hX.filt.le_ambient (k + 1)) le_rfl).sub
            ((hX.adapted k).mono (hX.filt.le_ambient k) le_rfl))).aestronglyMeasurable
        (M * C) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hg_bdd ω) (hC ω) (abs_nonneg _) hM0
    suffices habs_le : ∀ ε : ℝ, 0 < ε → |∫ ω, g ω * d ω ∂μ| ≤ ε * C * (μ Set.univ).toReal by
      by_contra hne0
      have hpos : 0 < |∫ ω, g ω * d ω ∂μ| := abs_pos.mpr hne0
      have hdenom_pos : 0 < C * (μ Set.univ).toReal + 1 := by positivity
      have h := habs_le (|∫ ω, g ω * d ω ∂μ| / (2 * (C * (μ Set.univ).toReal + 1))) (by positivity)
      have hle : |∫ ω, g ω * d ω ∂μ| / (2 * (C * (μ Set.univ).toReal + 1)) * (C * (μ Set.univ).toReal) <
          |∫ ω, g ω * d ω ∂μ| := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    intro ε hε
    let K : ℕ := Nat.ceil (M / ε) + 1
    let q : Ω → ℝ := fun ω => ε * (⌊g ω / ε⌋ : ℝ)
    let S : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
    have hq_in : ∀ ω, ⌊g ω / ε⌋ ∈ S := by
      intro ω
      rw [Finset.mem_Icc]
      have h1 : |g ω / ε| ≤ M / ε := by
        rw [abs_div, abs_of_pos hε]
        exact div_le_div_of_nonneg_right (hg_bdd ω) (le_of_lt hε)
      have h2 : M / ε ≤ (K : ℝ) - 1 := by
        have := Nat.le_ceil (M / ε)
        dsimp only [K]; push_cast; linarith
      have hlo : -((K : ℤ) : ℝ) ≤ (⌊g ω / ε⌋ : ℝ) := by
        have ha := Int.sub_one_lt_floor (g ω / ε)
        have hb := (abs_le.mp h1).1
        push_cast; linarith
      have hhi : (⌊g ω / ε⌋ : ℝ) ≤ ((K : ℤ) : ℝ) := by
        have ha := Int.floor_le (g ω / ε)
        have hb := (abs_le.mp h1).2
        push_cast; linarith
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    have hq_approx : ∀ ω, |g ω - q ω| ≤ ε := by
      intro ω
      dsimp only [q]
      have hlo := Int.floor_le (g ω / ε)
      have hhi := Int.lt_floor_add_one (g ω / ε)
      have h1 : 0 ≤ g ω - ε * (⌊g ω / ε⌋ : ℝ) := by
        have := (le_div_iff₀ hε).mp hlo; linarith
      have h2 : g ω - ε * (⌊g ω / ε⌋ : ℝ) < ε := by
        have := (div_lt_iff₀ hε).mp hhi; linarith
      rw [abs_of_nonneg h1]; exact le_of_lt h2
    have hset_F : ∀ m : ℤ, MeasurableSet[ℱ k] {ω | ⌊g ω / ε⌋ = m} := fun m => by
      have hI : {ω | ⌊g ω / ε⌋ = m} = {ω | (m : ℝ) * ε ≤ g ω} ∩ {ω | g ω < ((m : ℝ) + 1) * ε} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        rw [Int.floor_eq_iff, le_div_iff₀ hε, div_lt_iff₀ hε]
      rw [hI]
      exact (hg_meas measurableSet_Ici).inter (hg_meas measurableSet_Iio)
    have heq : (fun ω => q ω * d ω) =
        fun ω => ∑ m ∈ S, ({ω | ⌊g ω / ε⌋ = m}).indicator (fun ω => (ε * (m : ℝ)) * d ω) ω := by
      funext ω
      rw [Finset.sum_eq_single ⌊g ω / ε⌋]
      · rw [Set.indicator_of_mem rfl]
      · intro m _ hm; exact Set.indicator_of_notMem (fun h => hm (Eq.symm h)) _
      · intro hnot; exact (hnot (hq_in ω)).elim
    have hind_int : ∀ m ∈ S,
        Integrable (({ω | ⌊g ω / ε⌋ = m}).indicator (fun ω => (ε * (m : ℝ)) * d ω)) μ := fun m _ =>
      (hd_int.const_mul _).indicator (hX.filt.le_ambient k _ (hset_F m))
    have hq_int : Integrable (fun ω => q ω * d ω) μ := by
      rw [heq]; exact integrable_finset_sum' S hind_int
    have hq_zero : ∫ ω, q ω * d ω ∂μ = 0 := by
      rw [heq, integral_finset_sum' _ hind_int]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [integral_indicator (hX.filt.le_ambient k _ (hset_F m)), integral_const_mul,
          integral_sub (hX.integrable (k + 1)).integrableOn (hX.integrable k).integrableOn,
          hX.mart k _ (hset_F m), sub_self, mul_zero]
    calc |∫ ω, g ω * d ω ∂μ|
        = |∫ ω, (g ω - q ω) * d ω ∂μ| := by
            have hsub : ∫ ω, (g ω - q ω) * d ω ∂μ = ∫ ω, g ω * d ω ∂μ - ∫ ω, q ω * d ω ∂μ := by
              have : (fun ω => (g ω - q ω) * d ω) = fun ω => g ω * d ω - q ω * d ω := by
                funext ω; ring
              rw [this, integral_sub hgd_int hq_int]
            rw [hsub, hq_zero, sub_zero]
      _ ≤ ∫ ω, |(g ω - q ω) * d ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Ω, (ε * C) ∂μ := by
            refine integral_mono ((hgd_int.sub hq_int).abs |> fun h => by
              convert h using 1; funext ω; simp [sub_mul])
              (integrable_const _) fun ω => ?_
            rw [abs_mul]
            exact mul_le_mul (hq_approx ω) (hC ω) (abs_nonneg _) (le_of_lt hε)
      _ = ε * C * (μ Set.univ).toReal := by
            rw [integral_const, smul_eq_mul, Measure.real_def, mul_comm]
  · haveI : IsEmpty Ω := not_nonempty_iff.mp hne
    have hμ0 : μ = 0 := by ext s _; simp [Set.eq_empty_of_isEmpty s]
    rw [hμ0, integral_zero_measure]

/-- **Asymmetric Azuma–Hoeffding Martingale Concentration Inequality (1967)** (sharp constant):
    If `X` is a martingale on a probability space `(Ω, m₀, μ)` and for every `k < N` there exist
    bounded `ℱ k`-measurable `A k` and `c k > 0` with `A k ω ≤ X (k + 1) ω - X k ω ≤ A k ω + c k`,
    then with `V = ∑_{k < N} (c k)²` and any `t > 0`:
    1. `(μ {ω | t ≤ X N ω - X 0 ω}).toReal ≤ exp (-2 t² / V)`,
    2. `(μ {ω | t ≤ |X N ω - X 0 ω|}).toReal ≤ 2 * exp (-2 t² / V)`. -/
theorem azuma_hoeffding_asymmetric [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (hX : IsMartingale μ ℱ X)
    (N : ℕ) (A : ℕ → Ω → ℝ) (c : ℕ → ℝ) (hc_pos : ∀ k < N, 0 < c k)
    (hA_meas : ∀ k < N, Measurable[ℱ k] (A k))
    (hA_bdd : ∀ k < N, ∃ M : ℝ, ∀ ω, |A k ω| ≤ M)
    (hdiff_lo : ∀ k < N, ∀ ω, A k ω ≤ X (k + 1) ω - X k ω)
    (hdiff_hi : ∀ k < N, ∀ ω, X (k + 1) ω - X k ω ≤ A k ω + c k)
    {t : ℝ} (ht : 0 < t) (hN : 1 ≤ N) :
    let V := ∑ k ∈ Finset.range N, (c k) ^ 2
    (μ {ω | t ≤ X N ω - X 0 ω}).toReal ≤ Real.exp (-2 * t ^ 2 / V) ∧
    (μ {ω | t ≤ |X N ω - X 0 ω|}).toReal ≤ 2 * Real.exp (-2 * t ^ 2 / V) := by
  let V : ℝ := ∑ k ∈ Finset.range N, (c k) ^ 2
  have hV_pos : 0 < V := by
    have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
    exact lt_of_lt_of_le (sq_pos_of_pos (hc_pos 0 hN))
      (Finset.single_le_sum (fun k _ => sq_nonneg (c k)) h0)
  have htail_one : ∀ (Y : ℕ → Ω → ℝ) (B : ℕ → Ω → ℝ),
      IsMartingale μ ℱ Y →
      (∀ k < N, Measurable[ℱ k] (B k)) →
      (∀ k < N, ∃ M : ℝ, ∀ ω, |B k ω| ≤ M) →
      (∀ k < N, ∀ ω, B k ω ≤ Y (k + 1) ω - Y k ω) →
      (∀ k < N, ∀ ω, Y (k + 1) ω - Y k ω ≤ B k ω + c k) →
      (μ {ω | t ≤ Y N ω - Y 0 ω}).toReal ≤ Real.exp (-2 * t ^ 2 / V) := by
    intro Y B hY hB_meas hB_bdd hBlo hBhi
    have hdiff_bdd : ∀ k < N, ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, |Y (k + 1) ω - Y k ω| ≤ C := fun k hk => by
      obtain ⟨M, hM⟩ := hB_bdd k hk
      refine ⟨max M 0 + c k, by linarith [le_max_right M 0, hc_pos k hk], fun ω => ?_⟩
      have h1 := hBlo k hk ω
      have h2 := hBhi k hk ω
      have h3 := abs_le.mp (hM ω)
      exact abs_le.mpr ⟨by linarith [le_max_left M 0, hc_pos k hk],
        by linarith [le_max_left M 0, hc_pos k hk]⟩
    have hmgf : ∀ (lam : ℝ) (n : ℕ), n ≤ N →
        ∫ ω, Real.exp (lam * (Y n ω - Y 0 ω)) ∂μ ≤
          Real.exp ((lam ^ 2 / 8) * ∑ k ∈ Finset.range n, (c k) ^ 2) := by
      intro lam n
      induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hkN
        have hk_lt : k < N := hkN
        have hck : 0 < c k := hc_pos k hk_lt
        obtain ⟨Mk, hMk⟩ := hB_bdd k hk_lt
        have hMk' : ∀ ω, |B k ω| ≤ max Mk 0 := fun ω => le_trans (hMk ω) (le_max_left _ _)
        let M : ℝ := max Mk 0
        have hM_nn : 0 ≤ M := le_max_right _ _
        let S : Ω → ℝ := fun ω => Y k ω - Y 0 ω
        let D : Ω → ℝ := fun ω => Y (k + 1) ω - Y k ω
        have hS_bdd_ex : ∃ B_S : ℝ, 0 ≤ B_S ∧ ∀ ω, |S ω| ≤ B_S := by
          have htele : ∀ ω, S ω = ∑ j ∈ Finset.range k, (Y (j + 1) ω - Y j ω) := fun ω => by
            dsimp only [S]
            have hgen : ∀ m, Y m ω - Y 0 ω = ∑ j ∈ Finset.range m, (Y (j + 1) ω - Y j ω) := fun m => by
              induction m with
              | zero => simp
              | succ r ihr => rw [Finset.sum_range_succ, ← ihr]; ring
            exact hgen k
          choose Cj hCj_nn hCj using fun j : Fin k => hdiff_bdd j.1 (lt_trans j.2 hk_lt)
          refine ⟨∑ j : Fin k, Cj j, Finset.sum_nonneg fun j _ => hCj_nn j, fun ω => ?_⟩
          rw [htele ω, ← Fin.sum_univ_eq_sum_range (fun j => Y (j + 1) ω - Y j ω) k]
          exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => hCj j ω)
        obtain ⟨B_S, hBS_nn, hS_bdd⟩ := hS_bdd_ex
        obtain ⟨Ck, hCk_nn, hCk⟩ := hdiff_bdd k hk_lt
        have hS_meas : Measurable[ℱ k] S :=
          (hY.adapted k).sub ((hY.adapted 0).mono (hY.filt.mono (Nat.zero_le k)) le_rfl)
        have hE_meas : Measurable[ℱ k] (fun ω => Real.exp (lam * S ω)) :=
          Real.continuous_exp.measurable.comp (measurable_const.mul hS_meas)
        have hE_bdd : ∀ ω, |Real.exp (lam * S ω)| ≤ Real.exp (|lam| * B_S) := fun ω => by
          rw [abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr ?_
          calc lam * S ω ≤ |lam * S ω| := le_abs_self _
            _ = |lam| * |S ω| := abs_mul _ _
            _ ≤ |lam| * B_S := mul_le_mul_of_nonneg_left (hS_bdd ω) (abs_nonneg _)
        have hE_int : Integrable (fun ω => Real.exp (lam * S ω)) μ :=
          Integrable.of_bound (hE_meas.mono (hY.filt.le_ambient k) le_rfl).aestronglyMeasurable
            (Real.exp (|lam| * B_S)) (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hE_bdd ω)
        have hnext_int : Integrable (fun ω => Real.exp (lam * (Y (k + 1) ω - Y 0 ω))) μ := by
          refine Integrable.of_bound
            (Real.continuous_exp.measurable.comp (measurable_const.mul
              (((hY.adapted (k + 1)).mono (hY.filt.le_ambient (k + 1)) le_rfl).sub
                ((hY.adapted 0).mono (hY.filt.le_ambient 0) le_rfl)))).aestronglyMeasurable
            (Real.exp (|lam| * (B_S + Ck))) (ae_of_all _ fun ω => ?_)
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr ?_
          have hsum_abs : |Y (k + 1) ω - Y 0 ω| ≤ B_S + Ck := by
            rw [show Y (k + 1) ω - Y 0 ω = S ω + D ω by dsimp only [S, D]; ring]
            exact le_trans (abs_add_le _ _) (add_le_add (hS_bdd ω) (hCk ω))
          calc lam * (Y (k + 1) ω - Y 0 ω) ≤ |lam * (Y (k + 1) ω - Y 0 ω)| := le_abs_self _
            _ = |lam| * |Y (k + 1) ω - Y 0 ω| := abs_mul _ _
            _ ≤ |lam| * (B_S + Ck) := mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg _)
        -- Almost surely `B k ω ≤ 0 ≤ B k ω + c k` from the martingale property!
        have hB_ae_le : ∀ᵐ ω ∂μ, B k ω ≤ 0 := by
          let Epos : Set Ω := {ω | 0 < B k ω}
          have hE_F : MeasurableSet[ℱ k] Epos := (hB_meas k hk_lt) (measurableSet_Ioi (a := (0 : ℝ)))
          have hE_m : MeasurableSet[m₀] Epos := hY.filt.le_ambient k _ hE_F
          have hint0 : ∫ ω in Epos, D ω ∂μ = 0 := by
            rw [integral_sub (hY.integrable (k + 1)).integrableOn (hY.integrable k).integrableOn,
                hY.mart k Epos hE_F, sub_self]
          have hnn : 0 ≤ᵐ[μ.restrict Epos] D := by
            filter_upwards [ae_restrict_mem hE_m] with ω hω
            exact le_trans (le_of_lt hω) (hBlo k hk_lt ω)
          have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn
            ((hY.integrable (k + 1)).sub (hY.integrable k)).integrableOn).mp hint0
          have hae_imp : ∀ᵐ ω ∂μ, ω ∈ Epos → D ω = 0 := (ae_restrict_iff' hE_m).mp hae0
          filter_upwards [hae_imp] with ω hω
          by_contra hgt; push Not at hgt
          have h0 : D ω = 0 := hω hgt
          linarith [hBlo k hk_lt ω]
        have hBc_ae_nn : ∀ᵐ ω ∂μ, 0 ≤ B k ω + c k := by
          let Eneg : Set Ω := {ω | B k ω + c k < 0}
          have hE_F : MeasurableSet[ℱ k] Eneg :=
            ((hB_meas k hk_lt).add measurable_const) measurableSet_Iio
          have hE_m : MeasurableSet[m₀] Eneg := hY.filt.le_ambient k _ hE_F
          have hint0 : ∫ ω in Eneg, (-D ω) ∂μ = 0 := by
            rw [integral_neg,
                integral_sub (hY.integrable (k + 1)).integrableOn (hY.integrable k).integrableOn,
                hY.mart k Eneg hE_F, sub_self, neg_zero]
          have hnn : 0 ≤ᵐ[μ.restrict Eneg] (fun ω => -D ω) := by
            filter_upwards [ae_restrict_mem hE_m] with ω hω
            have hlt : B k ω + c k < 0 := hω
            change 0 ≤ -D ω; dsimp only [D]; linarith [hBhi k hk_lt ω]
          have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn
            ((hY.integrable (k + 1)).sub (hY.integrable k)).neg.integrableOn).mp hint0
          have hae_imp : ∀ᵐ ω ∂μ, ω ∈ Eneg → -D ω = 0 := (ae_restrict_iff' hE_m).mp hae0
          filter_upwards [hae_imp] with ω hω
          by_contra hlt; push Not at hlt
          have h0 : -D ω = 0 := hω hlt
          linarith [hBhi k hk_lt ω]
        let slope : Ω → ℝ := fun ω =>
          Real.exp (lam * S ω) * ((Real.exp (lam * (B k ω + c k)) - Real.exp (lam * B k ω)) / c k)
        have hslope_meas : Measurable[ℱ k] slope :=
          hE_meas.mul (((Real.continuous_exp.measurable.comp
            (measurable_const.mul ((hB_meas k hk_lt).add measurable_const))).sub
            (Real.continuous_exp.measurable.comp (measurable_const.mul (hB_meas k hk_lt)))).div_const _)
        let Mslope : ℝ :=
          Real.exp (|lam| * B_S) * ((Real.exp (|lam| * (M + c k)) + Real.exp (|lam| * M)) / c k)
        have hslope_bdd : ∀ ω, |slope ω| ≤ Mslope := fun ω => by
          dsimp only [slope, Mslope]
          rw [abs_mul, abs_div, abs_of_pos hck]
          refine mul_le_mul (hE_bdd ω) ?_ (div_nonneg (abs_nonneg _) (le_of_lt hck))
            (le_of_lt (Real.exp_pos (|lam| * B_S)))
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hck)
          have htri := abs_sub (Real.exp (lam * (B k ω + c k))) (Real.exp (lam * B k ω))
          rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at htri
          have he1 : Real.exp (lam * (B k ω + c k)) ≤ Real.exp (|lam| * (M + c k)) := by
            refine Real.exp_le_exp.mpr ?_
            have habs : |B k ω + c k| ≤ M + c k :=
              le_trans (abs_add_le _ _) (by rw [abs_of_pos hck]; linarith [hMk' ω])
            calc lam * (B k ω + c k) ≤ |lam * (B k ω + c k)| := le_abs_self _
              _ = |lam| * |B k ω + c k| := abs_mul _ _
              _ ≤ |lam| * (M + c k) := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
          have he2 : Real.exp (lam * B k ω) ≤ Real.exp (|lam| * M) := by
            refine Real.exp_le_exp.mpr ?_
            calc lam * B k ω ≤ |lam * B k ω| := le_abs_self _
              _ = |lam| * |B k ω| := abs_mul _ _
              _ ≤ |lam| * M := mul_le_mul_of_nonneg_left (hMk' ω) (abs_nonneg _)
          linarith
        have hslopeD_int : Integrable (fun ω => slope ω * D ω) μ :=
          Integrable.of_bound
            ((hslope_meas.mono (hY.filt.le_ambient k) le_rfl).mul
              (((hY.adapted (k + 1)).mono (hY.filt.le_ambient (k + 1)) le_rfl).sub
                ((hY.adapted k).mono (hY.filt.le_ambient k) le_rfl))).aestronglyMeasurable
            (Mslope * Ck) (ae_of_all _ fun ω => by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hslope_bdd ω) (hCk ω) (abs_nonneg _)
                (le_trans (abs_nonneg _) (hslope_bdd ω)))
        have hzero_cross : ∫ ω, slope ω * D ω ∂μ = 0 :=
          integral_mul_martingale_diff_eq_zero hY k hslope_meas hslope_bdd hCk
        have hae_le : (fun ω => Real.exp (lam * (Y (k + 1) ω - Y 0 ω))) ≤ᵐ[μ]
            fun ω => Real.exp (lam ^ 2 * (c k) ^ 2 / 8) * Real.exp (lam * S ω) + slope ω * D ω := by
          filter_upwards [hB_ae_le, hBc_ae_nn] with ω hBle hBcnn
          have hsplit : Real.exp (lam * (Y (k + 1) ω - Y 0 ω)) =
              Real.exp (lam * S ω) * Real.exp (lam * D ω) := by
            rw [← Real.exp_add]; congr 1; dsimp only [S, D]; ring
          rw [hsplit]
          have hconv := exp_le_linear_on_interval lam hck (hBlo k hk_lt ω) (hBhi k hk_lt ω)
          have hpt := hoeffding_asymmetric_mgf_pointwise lam hck hBle hBcnn
          have hcomb : Real.exp (lam * D ω) ≤
              Real.exp (lam ^ 2 * (c k) ^ 2 / 8) +
              ((Real.exp (lam * (B k ω + c k)) - Real.exp (lam * B k ω)) / c k) * D ω := by linarith
          have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt (Real.exp_pos (lam * S ω)))
          have hrhs : Real.exp (lam * S ω) * (Real.exp (lam ^ 2 * (c k) ^ 2 / 8) +
              ((Real.exp (lam * (B k ω + c k)) - Real.exp (lam * B k ω)) / c k) * D ω) =
              Real.exp (lam ^ 2 * (c k) ^ 2 / 8) * Real.exp (lam * S ω) + slope ω * D ω := by
            dsimp only [slope]; ring
          linarith
        have hint_step : ∫ ω, Real.exp (lam * (Y (k + 1) ω - Y 0 ω)) ∂μ ≤
            Real.exp (lam ^ 2 * (c k) ^ 2 / 8) * ∫ ω, Real.exp (lam * S ω) ∂μ := by
          have hle : ∫ ω, Real.exp (lam * (Y (k + 1) ω - Y 0 ω)) ∂μ ≤
              ∫ ω, (Real.exp (lam ^ 2 * (c k) ^ 2 / 8) * Real.exp (lam * S ω) + slope ω * D ω) ∂μ :=
            integral_mono_ae hnext_int
              ((hE_int.const_mul (Real.exp (lam ^ 2 * (c k) ^ 2 / 8))).add hslopeD_int) hae_le
          rw [integral_add (hE_int.const_mul _) hslopeD_int, integral_const_mul, hzero_cross,
              add_zero] at hle
          exact hle
        calc ∫ ω, Real.exp (lam * (Y (k + 1) ω - Y 0 ω)) ∂μ
            ≤ Real.exp (lam ^ 2 * (c k) ^ 2 / 8) * ∫ ω, Real.exp (lam * S ω) ∂μ := hint_step
          _ ≤ Real.exp (lam ^ 2 * (c k) ^ 2 / 8) *
              Real.exp ((lam ^ 2 / 8) * ∑ j ∈ Finset.range k, (c j) ^ 2) :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hkN)) (le_of_lt (Real.exp_pos _))
          _ = Real.exp ((lam ^ 2 / 8) * ∑ j ∈ Finset.range (k + 1), (c j) ^ 2) := by
              rw [← Real.exp_add, Finset.sum_range_succ]; congr 1; ring
    let lam : ℝ := 4 * t / V
    have hlam_pos : 0 < lam := by positivity
    let E : Set Ω := {ω | t ≤ Y N ω - Y 0 ω}
    have hE_m : MeasurableSet[m₀] E :=
      (((hY.adapted N).mono (hY.filt.le_ambient N) le_rfl).sub
        ((hY.adapted 0).mono (hY.filt.le_ambient 0) le_rfl)) measurableSet_Ici
    have hY_exp_int : Integrable (fun ω => Real.exp (lam * (Y N ω - Y 0 ω))) μ := by
      choose Cj hCj_nn hCj using fun j : Fin N => hdiff_bdd j.1 j.2
      let Btot : ℝ := ∑ j : Fin N, Cj j
      refine Integrable.of_bound
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          (((hY.adapted N).mono (hY.filt.le_ambient N) le_rfl).sub
            ((hY.adapted 0).mono (hY.filt.le_ambient 0) le_rfl)))).aestronglyMeasurable
        (Real.exp (|lam| * Btot)) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have htele : Y N ω - Y 0 ω = ∑ j : Fin N, (Y (j.1 + 1) ω - Y j.1 ω) := by
        rw [Fin.sum_univ_eq_sum_range (fun j => Y (j + 1) ω - Y j ω) N]
        have hgen : ∀ m, Y m ω - Y 0 ω = ∑ j ∈ Finset.range m, (Y (j + 1) ω - Y j ω) := fun m => by
          induction m with | zero => simp | succ r ihr => rw [Finset.sum_range_succ, ← ihr]; ring
        exact hgen N
      have hsum_abs : |Y N ω - Y 0 ω| ≤ Btot := by
        rw [htele]
        exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => hCj j ω)
      calc lam * (Y N ω - Y 0 ω) ≤ |lam * (Y N ω - Y 0 ω)| := le_abs_self _
        _ = |lam| * |Y N ω - Y 0 ω| := abs_mul _ _
        _ ≤ |lam| * Btot := mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg _)
    have hmarkov : Real.exp (lam * t) * (μ E).toReal ≤ Real.exp ((lam ^ 2 / 8) * V) := by
      calc Real.exp (lam * t) * (μ E).toReal
          = ∫ _ in E, Real.exp (lam * t) ∂μ := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
        _ ≤ ∫ ω in E, Real.exp (lam * (Y N ω - Y 0 ω)) ∂μ :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top μ E)) hY_exp_int.integrableOn hE_m
              fun ω hω => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω (le_of_lt hlam_pos))
        _ ≤ ∫ ω, Real.exp (lam * (Y N ω - Y 0 ω)) ∂μ :=
            setIntegral_le_integral hY_exp_int (ae_of_all _ fun _ => le_of_lt (Real.exp_pos _))
        _ ≤ Real.exp ((lam ^ 2 / 8) * V) := hmgf lam N le_rfl
    have hdiv : (μ E).toReal ≤ Real.exp ((lam ^ 2 / 8) * V - lam * t) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]; linarith
    have hexp_eq : (lam ^ 2 / 8) * V - lam * t = -2 * t ^ 2 / V := by
      dsimp only [lam]; field_simp [ne_of_gt hV_pos]; ring
    rwa [hexp_eq] at hdiv
  have hupper := htail_one X A hX hA_meas hA_bdd hdiff_lo hdiff_hi
  have hneg_mart : IsMartingale μ ℱ (fun n ω => -X n ω) :=
    ⟨hX.filt, fun n => (hX.adapted n).neg, fun n => (hX.integrable n).neg,
     fun n S hS => by simp only [integral_neg, hX.mart n S hS]⟩
  let A' : ℕ → Ω → ℝ := fun k ω => -(A k ω + c k)
  have hA'_meas : ∀ k < N, Measurable[ℱ k] (A' k) := fun k hk =>
    ((hA_meas k hk).add measurable_const).neg
  have hA'_bdd : ∀ k < N, ∃ M : ℝ, ∀ ω, |A' k ω| ≤ M := fun k hk => by
    obtain ⟨M, hM⟩ := hA_bdd k hk
    exact ⟨M + c k, fun ω => by
      dsimp only [A']; rw [abs_neg]
      exact le_trans (abs_add_le _ _) (by rw [abs_of_pos (hc_pos k hk)]; linarith [hM ω])⟩
  have hlower : (μ {ω | t ≤ -(X N ω - X 0 ω)}).toReal ≤ Real.exp (-2 * t ^ 2 / V) := by
    have h := htail_one (fun n ω => -X n ω) A' hneg_mart hA'_meas hA'_bdd
      (fun k hk ω => by dsimp only [A']; linarith [hdiff_hi k hk ω])
      (fun k hk ω => by dsimp only [A']; linarith [hdiff_lo k hk ω])
    have heq : {ω | t ≤ -X N ω - -X 0 ω} = {ω | t ≤ -(X N ω - X 0 ω)} := by
      ext ω; simp only [Set.mem_ofPred_eq]; ring_nf
    rwa [heq] at h
  have htwo : (μ {ω | t ≤ |X N ω - X 0 ω|}).toReal ≤ 2 * Real.exp (-2 * t ^ 2 / V) := by
    have hsub : {ω | t ≤ |X N ω - X 0 ω|} ⊆ {ω | t ≤ X N ω - X 0 ω} ∪ {ω | t ≤ -(X N ω - X 0 ω)} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      rcases le_or_gt 0 (X N ω - X 0 ω) with h | h
      · left; rwa [abs_of_nonneg h] at hω
      · right; rwa [abs_of_neg h] at hω
    have hμ_le : μ {ω | t ≤ |X N ω - X 0 ω|} ≤
        μ {ω | t ≤ X N ω - X 0 ω} + μ {ω | t ≤ -(X N ω - X 0 ω)} :=
      le_trans (measure_mono hsub) (measure_union_le _ _)
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hμ_le
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hreal
    linarith
  exact ⟨hupper, htwo⟩

/-! ## Section 3: Symmetric Azuma–Hoeffding Inequality (1967) -/

/-- **Symmetric Azuma–Hoeffding Martingale Concentration Inequality (1967)**:
    For any martingale `X` with `|X (k + 1) - X k| ≤ c k` (`c k > 0`),
    `P(X N - X 0 ≥ t) ≤ exp(-t² / (2 ∑ c k²))` and `P(|X N - X 0| ≥ t) ≤ 2 exp(-t² / (2 ∑ c k²))`. -/
theorem azuma_hoeffding_symmetric [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (hX : IsMartingale μ ℱ X)
    (N : ℕ) (c : ℕ → ℝ) (hc_pos : ∀ k < N, 0 < c k)
    (hdiff : ∀ k < N, ∀ ω, |X (k + 1) ω - X k ω| ≤ c k)
    {t : ℝ} (ht : 0 < t) (hN : 1 ≤ N) :
    let V := ∑ k ∈ Finset.range N, (c k) ^ 2
    (μ {ω | t ≤ X N ω - X 0 ω}).toReal ≤ Real.exp (-t ^ 2 / (2 * V)) ∧
    (μ {ω | t ≤ |X N ω - X 0 ω|}).toReal ≤ 2 * Real.exp (-t ^ 2 / (2 * V)) := by
  have h := azuma_hoeffding_asymmetric hX N (fun k _ => -c k) (fun k => 2 * c k)
    (fun k hk => by linarith [hc_pos k hk])
    (fun _ _ => measurable_const)
    (fun k hk => ⟨c k, fun _ => by rw [abs_neg, abs_of_pos (hc_pos k hk)]⟩)
    (fun k hk ω => (abs_le.mp (hdiff k hk ω)).1)
    (fun k hk ω => by linarith [(abs_le.mp (hdiff k hk ω)).2]) ht hN
  have hV_eq : ∑ k ∈ Finset.range N, (2 * c k) ^ 2 = 4 * ∑ k ∈ Finset.range N, (c k) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have hV_pos : 0 < ∑ k ∈ Finset.range N, (c k) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (hc_pos 0 hN))
      (Finset.single_le_sum (fun k _ => sq_nonneg (c k)) (Finset.mem_range.mpr hN))
  have hexp : -2 * t ^ 2 / (∑ k ∈ Finset.range N, (2 * c k) ^ 2) =
      -t ^ 2 / (2 * ∑ k ∈ Finset.range N, (c k) ^ 2) := by
    rw [hV_eq]; field_simp [ne_of_gt hV_pos]; ring
  simpa only [hexp] using h

/-! ## Section 4: Finite Product Spaces, Doob Exposure Martingale & McDiarmid's Inequality (1989) -/

section McDiarmid

variable {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- Product probability weight `∏ i, p i (x i)` on `∀ i : Fin n, α i`. -/
def prodWeight (p : ∀ i, α i → ℝ) (x : ∀ i, α i) : ℝ :=
  ∏ i : Fin n, p i (x i)

lemma prodWeight_nonneg {p : ∀ i, α i → ℝ} (hp_nn : ∀ i a, 0 ≤ p i a) (x : ∀ i, α i) :
    0 ≤ prodWeight p x :=
  Finset.prod_nonneg fun i _ => hp_nn i (x i)

lemma sum_prodWeight {p : ∀ i, α i → ℝ} (hp_sum : ∀ i, ∑ a : α i, p i a = 1) :
    ∑ x : (∀ i, α i), prodWeight p x = 1 := by
  unfold prodWeight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => hp_sum i

/-- Discrete product probability measure on `∀ i : Fin n, α i` (with discrete σ-algebra `⊤`). -/
noncomputable def prodMeasure (p : ∀ i, α i → ℝ) :
    @Measure (∀ i, α i) ⊤ :=
  letI : MeasurableSpace (∀ i, α i) := ⊤
  ∑ x : (∀ i, α i), ENNReal.ofReal (prodWeight p x) • Measure.dirac x

lemma prodMeasure_apply (p : ∀ i, α i → ℝ) (S : Set (∀ i, α i)) :
    letI : MeasurableSpace (∀ i, α i) := ⊤
    prodMeasure p S = ∑ x : (∀ i, α i), ENNReal.ofReal (prodWeight p x) * S.indicator 1 x := by
  letI : MeasurableSpace (∀ i, α i) := ⊤
  unfold prodMeasure
  have hsum : ∀ (s : Finset (∀ i, α i)),
      (∑ x ∈ s, ENNReal.ofReal (prodWeight p x) • (Measure.dirac x : Measure (∀ i, α i))) S =
      ∑ x ∈ s, ENNReal.ofReal (prodWeight p x) * S.indicator 1 x := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
          Measure.dirac_apply' a trivial, ih, Finset.sum_insert ha]
  exact hsum Finset.univ

lemma prodMeasure_isProbability {p : ∀ i, α i → ℝ}
    (hp_nn : ∀ i a, 0 ≤ p i a) (hp_sum : ∀ i, ∑ a : α i, p i a = 1) :
    letI : MeasurableSpace (∀ i, α i) := ⊤
    IsProbabilityMeasure (prodMeasure p) := by
  letI : MeasurableSpace (∀ i, α i) := ⊤
  refine ⟨?_⟩
  rw [prodMeasure_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => prodWeight_nonneg hp_nn x),
      sum_prodWeight hp_sum, ENNReal.ofReal_one]

lemma prodMeasure_toReal {p : ∀ i, α i → ℝ} (hp_nn : ∀ i a, 0 ≤ p i a)
    (S : Set (∀ i, α i)) [DecidablePred (· ∈ S)] :
    letI : MeasurableSpace (∀ i, α i) := ⊤
    (prodMeasure p S).toReal = ∑ x : (∀ i, α i), if x ∈ S then prodWeight p x else 0 := by
  letI : MeasurableSpace (∀ i, α i) := ⊤
  rw [prodMeasure_apply, ENNReal.toReal_sum (fun x _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      by_cases hx : x ∈ S <;> simp [Set.indicator, hx]))]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ S
  · simp [Set.indicator_of_mem hx, hx, ENNReal.toReal_ofReal (prodWeight_nonneg hp_nn x)]
  · simp [Set.indicator_of_notMem hx, hx]

lemma integral_prodMeasure {p : ∀ i, α i → ℝ} (hp_nn : ∀ i a, 0 ≤ p i a)
    (g : (∀ i, α i) → ℝ) :
    letI : MeasurableSpace (∀ i, α i) := ⊤
    ∫ x, g x ∂(prodMeasure p) = ∑ x : (∀ i, α i), prodWeight p x * g x := by
  letI : MeasurableSpace (∀ i, α i) := ⊤
  unfold prodMeasure
  have hfin_pt : ∀ x : (∀ i, α i),
      IsFiniteMeasure (ENNReal.ofReal (prodWeight p x) • (Measure.dirac x : Measure (∀ i, α i))) := fun x => by
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' x trivial]
    simp [ENNReal.ofReal_lt_top]
  have hsum : ∀ (s : Finset (∀ i, α i)),
      IsFiniteMeasure (∑ x ∈ s, ENNReal.ofReal (prodWeight p x) • (Measure.dirac x : Measure (∀ i, α i))) ∧
      ∫ x, g x ∂(∑ x ∈ s, ENNReal.ofReal (prodWeight p x) • (Measure.dirac x : Measure (∀ i, α i))) =
      ∑ x ∈ s, prodWeight p x * g x := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simp; infer_instance, by simp⟩
    | @insert a s ha ih =>
      haveI := hfin_pt a
      haveI := ih.1
      rw [Finset.sum_insert ha]
      refine ⟨inferInstance, ?_⟩
      rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
          integral_smul_measure, integral_dirac, smul_eq_mul,
          ENNReal.toReal_ofReal (prodWeight_nonneg hp_nn a), ih.2, Finset.sum_insert ha]
  exact (hsum Finset.univ).2

lemma setIntegral_prodMeasure {p : ∀ i, α i → ℝ} (hp_nn : ∀ i a, 0 ≤ p i a)
    (S : Set (∀ i, α i)) [DecidablePred (· ∈ S)] (g : (∀ i, α i) → ℝ) :
    letI : MeasurableSpace (∀ i, α i) := ⊤
    ∫ x in S, g x ∂(prodMeasure p) = ∑ x : (∀ i, α i), if x ∈ S then prodWeight p x * g x else 0 := by
  let _ : MeasurableSpace (∀ i, α i) := ⊤
  have hSm : MeasurableSet S := trivial
  rw [← integral_indicator hSm, integral_prodMeasure hp_nn]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ S
  · simp [Set.indicator_of_mem hx, hx]
  · simp [Set.indicator_of_notMem hx, hx]

/-- Prefix σ-algebra `ℱ_k` generated by coordinates `i < k`. -/
abbrev prefixFilt (n : ℕ) (α : Fin n → Type*) (k : ℕ) : MeasurableSpace (∀ i, α i) :=
  MeasurableSpace.comap (fun x : (∀ i, α i) => fun j : {j : Fin n // j.1 < k} => x j.1) ⊤

lemma prefixFilt_isFiltration :
    letI : MeasurableSpace (∀ i, α i) := ⊤
    IsFiltration (prefixFilt n α) := by
  letI : MeasurableSpace (∀ i, α i) := ⊤
  refine ⟨fun k _ _ => trivial, fun k₁ k₂ hk S hS => ?_⟩
  rcases hS with ⟨T, _, rfl⟩
  let restrict : (∀ j : {j : Fin n // j.1 < k₂}, α j.1) → (∀ j : {j : Fin n // j.1 < k₁}, α j.1) :=
    fun v j => v ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  exact ⟨restrict ⁻¹' T, trivial, rfl⟩

/-- Explicit **Doob Exposure Martingale** `X_k(x) = E[f(x₀, …, x_{k-1}, Z_k, …, Z_{n-1})]`. -/
def doobExposure (p : ∀ i, α i → ℝ) (f : (∀ i, α i) → ℝ) (k : ℕ) (x : ∀ i, α i) : ℝ :=
  ∑ y : (∀ i, α i),
    (∏ i : Fin n, if i.1 < k then (if y i = x i then (1 : ℝ) else 0) else p i (y i)) * f y

lemma doobExposure_zero (p : ∀ i, α i → ℝ) (f : (∀ i, α i) → ℝ) (x : ∀ i, α i) :
    doobExposure p f 0 x = ∑ y : (∀ i, α i), prodWeight p y * f y := by
  unfold doobExposure prodWeight
  refine Finset.sum_congr rfl fun y _ => by simp

lemma doobExposure_full (p : ∀ i, α i → ℝ) (f : (∀ i, α i) → ℝ) (x : ∀ i, α i) :
    doobExposure p f n x = f x := by
  unfold doobExposure
  rw [Finset.sum_eq_single x]
  · simp [Fin.is_lt]
  · intro y _ hyx
    have hex : ∃ i : Fin n, y i ≠ x i := by
      by_contra hall; push Not at hall; exact hyx (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hprod0 : (∏ j : Fin n, if j.1 < n then (if y j = x j then (1 : ℝ) else 0) else p j (y j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [i.2, hi])
    rw [hprod0, zero_mul]
  · intro hnot; exact (hnot (Finset.mem_univ x)).elim

lemma doobExposure_eq_of_prefix (p : ∀ i, α i → ℝ) (f : (∀ i, α i) → ℝ) (k : ℕ)
    {x x' : ∀ i, α i} (h : ∀ i : Fin n, i.1 < k → x i = x' i) :
    doobExposure p f k x = doobExposure p f k x' := by
  unfold doobExposure
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i.1 < k
  · simp only [hi, ↓reduceIte, h i hi]
  · simp only [hi, ↓reduceIte]

lemma measurable_prefixFilt_of_depends_prefix {k : ℕ} {g : (∀ i, α i) → ℝ}
    (hdep : ∀ x x', (∀ i : Fin n, i.1 < k → x i = x' i) → g x = g x') :
    Measurable[prefixFilt n α k] g := by
  intro S _
  refine ⟨{v : ∀ j : {j : Fin n // j.1 < k}, α j.1 |
      ∃ x : (∀ i, α i), (∀ j : {j : Fin n // j.1 < k}, x j.1 = v j) ∧ g x ∈ S}, trivial, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x', hxx', hx'S⟩
    have hgx : g x = g x' := hdep x x' fun i hi => (hxx' ⟨i, hi⟩).symm
    rwa [hgx]
  · intro hxS
    exact ⟨x, fun _ => rfl, hxS⟩

/-- **Tower Property of the Doob Exposure Martingale**: `∫_A X_k = ∫_A f` for every `A ∈ ℱ_k`,
    immediately yielding `IsMartingale (prodMeasure p) (prefixFilt n α) (doobExposure p f)`. -/
theorem doobExposure_isMartingale {p : ∀ i, α i → ℝ}
    (hp_nn : ∀ i a, 0 ≤ p i a) (hp_sum : ∀ i, ∑ a : α i, p i a = 1)
    (f : (∀ i, α i) → ℝ) :
    letI : MeasurableSpace (∀ i, α i) := ⊤
    IsMartingale (prodMeasure p) (prefixFilt n α) (doobExposure p f) := by
  classical
  let _ : MeasurableSpace (∀ i, α i) := ⊤
  have _ : IsProbabilityMeasure (prodMeasure p) := prodMeasure_isProbability hp_nn hp_sum
  have hcond : ∀ (k : ℕ) (A : Set (∀ i, α i)), MeasurableSet[prefixFilt n α k] A →
      ∫ x in A, doobExposure p f k x ∂(prodMeasure p) = ∫ x in A, f x ∂(prodMeasure p) := by
    intro k A hA
    rcases hA with ⟨T, _, rfl⟩
    rw [setIntegral_prodMeasure hp_nn, setIntegral_prodMeasure hp_nn]
    have hA_inv : ∀ x y : (∀ i, α i), (∀ i : Fin n, i.1 < k → y i = x i) →
        (x ∈ (fun x : ∀ i, α i => fun j : {j : Fin n // j.1 < k} => x j.1) ⁻¹' T ↔
         y ∈ (fun x : ∀ i, α i => fun j : {j : Fin n // j.1 < k} => x j.1) ⁻¹' T) := by
      intro x y hxy
      have hproj : (fun j : {j : Fin n // j.1 < k} => x j.1) =
          (fun j : {j : Fin n // j.1 < k} => y j.1) :=
        funext fun j => (hxy j.1 j.2).symm
      simp only [Set.mem_preimage, hproj]
    let Aset : Set (∀ i, α i) :=
      (fun x : ∀ i, α i => fun j : {j : Fin n // j.1 < k} => x j.1) ⁻¹' T
    -- Expand `doobExposure` and swap sums via `Finset.sum_comm`!
    have hlhs : (∑ x : (∀ i, α i), if x ∈ Aset then prodWeight p x * doobExposure p f k x else 0) =
        ∑ y : (∀ i, α i),
          (∑ x : (∀ i, α i),
            (if x ∈ Aset then (1 : ℝ) else 0) * prodWeight p x *
              (∏ i : Fin n, if i.1 < k then (if y i = x i then (1 : ℝ) else 0) else p i (y i))) * f y := by
      calc (∑ x : (∀ i, α i), if x ∈ Aset then prodWeight p x * doobExposure p f k x else 0)
          = ∑ x : (∀ i, α i), ∑ y : (∀ i, α i),
              ((if x ∈ Aset then (1 : ℝ) else 0) * prodWeight p x *
                (∏ i : Fin n, if i.1 < k then (if y i = x i then (1 : ℝ) else 0) else p i (y i))) * f y := by
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hx : x ∈ Aset
              · simp only [hx, ↓reduceIte, one_mul, doobExposure, Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => by ring
              · simp only [hx, ↓reduceIte, zero_mul, Finset.sum_const_zero]
        _ = ∑ y : (∀ i, α i), ∑ x : (∀ i, α i),
              ((if x ∈ Aset then (1 : ℝ) else 0) * prodWeight p x *
                (∏ i : Fin n, if i.1 < k then (if y i = x i then (1 : ℝ) else 0) else p i (y i))) * f y :=
              Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
    rw [hlhs]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcoeff : (∑ x : (∀ i, α i),
        (if x ∈ Aset then (1 : ℝ) else 0) * prodWeight p x *
          (∏ i : Fin n, if i.1 < k then (if y i = x i then (1 : ℝ) else 0) else p i (y i))) =
        if y ∈ Aset then prodWeight p y else 0 := by
      have hterm : ∀ x : (∀ i, α i),
          (if x ∈ Aset then (1 : ℝ) else 0) * prodWeight p x *
            (∏ i : Fin n, if i.1 < k then (if y i = x i then (1 : ℝ) else 0) else p i (y i)) =
          (if y ∈ Aset then (1 : ℝ) else 0) *
            ∏ i : Fin n, p i (x i) * (if i.1 < k then (if y i = x i then (1 : ℝ) else 0) else p i (y i)) := by
        intro x
        rw [Finset.prod_mul_distrib]
        change (if x ∈ Aset then (1 : ℝ) else 0) * prodWeight p x * _ =
          (if y ∈ Aset then (1 : ℝ) else 0) * (prodWeight p x * _)
        by_cases hpre : ∀ i : Fin n, i.1 < k → y i = x i
        · have hiff := hA_inv x y hpre
          simp only [Aset] at hiff ⊢
          rw [hiff]; ring
        · push Not at hpre
          obtain ⟨i, hi, hne⟩ := hpre
          have h0 : (∏ j : Fin n, if j.1 < k then (if y j = x j then (1 : ℝ) else 0) else p j (y j)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hne])
          rw [h0]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      let g : ∀ i : Fin n, α i → ℝ := fun i a =>
        p i a * (if i.1 < k then (if y i = a then (1 : ℝ) else 0) else p i (y i))
      have hprod_sum : (∑ x : (∀ i, α i),
          ∏ i : Fin n, p i (x i) * (if i.1 < k then (if y i = x i then (1 : ℝ) else 0) else p i (y i))) =
          ∏ i : Fin n, ∑ a : α i, g i a := by
        change (∑ x : (∀ i, α i), ∏ i : Fin n, g i (x i)) = _
        exact (Fintype.prod_sum g).symm
      rw [hprod_sum]
      have hprod_eq : (∏ i : Fin n, ∑ a : α i, g i a) = prodWeight p y := by
        unfold prodWeight
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp only [g]
        split_ifs with hi
        · rw [Finset.sum_eq_single (y i)]
          · simp
          · intro a _ hay; simp [Ne.symm hay]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        · rw [← Finset.sum_mul, hp_sum i, one_mul]
      rw [hprod_eq]
      split_ifs <;> ring
    rw [hcoeff]
    split_ifs <;> ring
  refine ⟨prefixFilt_isFiltration,
    fun k => measurable_prefixFilt_of_depends_prefix (fun _ _ h => doobExposure_eq_of_prefix p f k h),
    fun _ => Integrable.of_finite,
    fun k A hA => ?_⟩
  rw [hcond k A hA, hcond (k + 1) A (prefixFilt_isFiltration.mono (Nat.le_succ k) A hA)]

/-- Coordinatewise oscillation bound on the Doob exposure martingale. -/
lemma doobExposure_update_osc {p : ∀ i, α i → ℝ}
    (hp_nn : ∀ i a, 0 ≤ p i a) (hp_sum : ∀ i, ∑ a : α i, p i a = 1)
    {f : (∀ i, α i) → ℝ} {c : Fin n → ℝ}
    (hbdd : ∀ (i : Fin n) (x y : ∀ j, α j), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i)
    {k : ℕ} (hk : k < n) (x : ∀ i, α i) (u v : α ⟨k, hk⟩) :
    |doobExposure p f (k + 1) (Function.update x ⟨k, hk⟩ u) -
     doobExposure p f (k + 1) (Function.update x ⟨k, hk⟩ v)| ≤ c ⟨k, hk⟩ := by
  let ik : Fin n := ⟨k, hk⟩
  -- Key identity: `doobExposure (k+1) (update x ik w) = ∑ y, W_k(x, y) * f (update y ik w)`!
  have hrep : ∀ w : α ik,
      doobExposure p f (k + 1) (Function.update x ik w) =
      ∑ y : (∀ i, α i),
        (∏ i : Fin n, if i.1 < k then (if y i = x i then (1 : ℝ) else 0) else p i (y i)) *
          f (Function.update y ik w) := by
    intro w
    unfold doobExposure
    -- Rewrite both sums via `Equiv.piSplitAt ik`!
    let e := Equiv.piSplitAt ik α
    rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
    -- On LHS, only `a = w` contributes; on RHS, `∑ a, p ik a = 1` factors out!
    have hsplit_lhs : ∀ (a : α ik) (r : ∀ j : {j : Fin n // j ≠ ik}, α j.1),
        (∏ i : Fin n, if i.1 < k + 1 then
            (if e.symm (a, r) i = Function.update x ik w i then (1 : ℝ) else 0)
          else p i (e.symm (a, r) i)) * f (e.symm (a, r)) =
        (if a = w then (1 : ℝ) else 0) *
          ((∏ j : {j : Fin n // j ≠ ik},
            if j.1.1 < k then (if r j = x j.1 then (1 : ℝ) else 0) else p j.1 (r j)) *
            f (e.symm (a, r))) := by
      intro a r
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ik)]
      have hik_lt : ik.1 < k + 1 := Nat.lt_succ_self k
      have hik_e : e.symm (a, r) ik = a := by simp [e]
      have hik_upd : Function.update x ik w ik = w := Function.update_self ik w x
      simp only [hik_lt, ↓reduceIte, hik_e, hik_upd]
      have hprod_rest : (∏ i ∈ Finset.univ.erase ik,
          if i.1 < k + 1 then (if e.symm (a, r) i = Function.update x ik w i then (1 : ℝ) else 0)
          else p i (e.symm (a, r) i)) =
          ∏ j : {j : Fin n // j ≠ ik},
            if j.1.1 < k then (if r j = x j.1 then (1 : ℝ) else 0) else p j.1 (r j) := by
        rw [Finset.prod_subtype (Finset.univ.erase ik) (p := fun j => j ≠ ik) (fun j => by simp)]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hlt_iff : j.1.1 < k + 1 ↔ j.1.1 < k := by
          have hne : j.1.1 ≠ k := fun h => j.2 (Fin.ext h)
          omega
        have hej : e.symm (a, r) j.1 = r j := by simp [e, j.2]
        have hupdj : Function.update x ik w j.1 = x j.1 := Function.update_of_ne j.2 w x
        simp only [hlt_iff, hej, hupdj]
      rw [hprod_rest]; ring
    have hsplit_rhs : ∀ (a : α ik) (r : ∀ j : {j : Fin n // j ≠ ik}, α j.1),
        (∏ i : Fin n, if i.1 < k then (if e.symm (a, r) i = x i then (1 : ℝ) else 0) else p i (e.symm (a, r) i)) *
          f (Function.update (e.symm (a, r)) ik w) =
        p ik a *
          ((∏ j : {j : Fin n // j ≠ ik},
            if j.1.1 < k then (if r j = x j.1 then (1 : ℝ) else 0) else p j.1 (r j)) *
            f (e.symm (w, r))) := by
      intro a r
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ik)]
      have hik_notlt : ¬ (ik.1 < k) := lt_irrefl k
      have hik_e : e.symm (a, r) ik = a := by simp [e]
      simp only [hik_notlt, ↓reduceIte, hik_e]
      have hupd_eq : Function.update (e.symm (a, r)) ik w = e.symm (w, r) := by
        ext i; by_cases hi : i = ik
        · subst hi; simp [e]
        · simp [e, hi]
      have hprod_rest : (∏ i ∈ Finset.univ.erase ik,
          if i.1 < k then (if e.symm (a, r) i = x i then (1 : ℝ) else 0) else p i (e.symm (a, r) i)) =
          ∏ j : {j : Fin n // j ≠ ik},
            if j.1.1 < k then (if r j = x j.1 then (1 : ℝ) else 0) else p j.1 (r j) := by
        rw [Finset.prod_subtype (Finset.univ.erase ik) (p := fun j => j ≠ ik) (fun j => by simp)]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hej : e.symm (a, r) j.1 = r j := by simp [e, j.2]
        simp only [hej]
      rw [hupd_eq, hprod_rest]; ring
    simp_rw [hsplit_lhs, hsplit_rhs]
    rw [Finset.sum_eq_single w]
    · simp only [↓reduceIte, one_mul]
      have hfactor : ∀ r : (∀ j : {j : Fin n // j ≠ ik}, α j.1),
          (∑ a : α ik, p ik a * ((∏ j : {j : Fin n // j ≠ ik},
            if j.1.1 < k then (if r j = x j.1 then (1 : ℝ) else 0) else p j.1 (r j)) *
            f (e.symm (w, r)))) =
          (∏ j : {j : Fin n // j ≠ ik},
            if j.1.1 < k then (if r j = x j.1 then (1 : ℝ) else 0) else p j.1 (r j)) *
            f (e.symm (w, r)) := fun r => by
        rw [← Finset.sum_mul, hp_sum ik, one_mul]
      rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl fun r _ => hfactor r).symm
    · intro a _ haw
      refine Finset.sum_eq_zero fun r _ => by simp [haw]
    · intro hnot; exact (hnot (Finset.mem_univ w)).elim
  rw [hrep u, hrep v, ← Finset.sum_sub_distrib]
  have hW_nn : ∀ y : (∀ i, α i),
      0 ≤ ∏ i : Fin n, if i.1 < k then (if y i = x i then (1 : ℝ) else 0) else p i (y i) := fun y =>
    Finset.prod_nonneg fun i _ => by
      by_cases hi : i.1 < k
      · simp only [hi, ↓reduceIte]; split_ifs <;> norm_num
      · simp only [hi, ↓reduceIte]; exact hp_nn i (y i)
  have hW_sum : (∑ y : (∀ i, α i),
      ∏ i : Fin n, if i.1 < k then (if y i = x i then (1 : ℝ) else 0) else p i (y i)) = 1 := by
    let g : ∀ i : Fin n, α i → ℝ := fun i a => if i.1 < k then (if a = x i then (1 : ℝ) else 0) else p i a
    change (∑ y : (∀ i, α i), ∏ i : Fin n, g i (y i)) = 1
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun i _ => ?_
    dsimp only [g]
    split_ifs with hi
    · rw [Finset.sum_eq_single (x i)]
      · simp
      · intro a _ hax; simp [hax]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · exact hp_sum i
  calc |∑ y : (∀ i, α i),
        ((∏ i : Fin n, if i.1 < k then (if y i = x i then (1 : ℝ) else 0) else p i (y i)) *
          f (Function.update y ik u) -
         (∏ i : Fin n, if i.1 < k then (if y i = x i then (1 : ℝ) else 0) else p i (y i)) *
          f (Function.update y ik v))|
      ≤ ∑ y : (∀ i, α i),
          |(∏ i : Fin n, if i.1 < k then (if y i = x i then (1 : ℝ) else 0) else p i (y i)) *
            (f (Function.update y ik u) - f (Function.update y ik v))| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun y _ => ?_)
          rw [mul_sub]
    _ ≤ ∑ y : (∀ i, α i),
          (∏ i : Fin n, if i.1 < k then (if y i = x i then (1 : ℝ) else 0) else p i (y i)) * c ik := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [abs_mul, abs_of_nonneg (hW_nn y)]
          refine mul_le_mul_of_nonneg_left (hbdd ik _ _ fun j hj => ?_) (hW_nn y)
          rw [Function.update_of_ne hj, Function.update_of_ne hj]
    _ = c ik := by rw [← Finset.sum_mul, hW_sum, one_mul]

/-- **McDiarmid's Bounded-Differences Inequality (1989)** (proved 100% from scratch, exact sharp
    constant): For independent finite random variables `X_0, …, X_{n-1}` with product distribution
    `prodMeasure p` and any `f : (∀ i, α i) → ℝ` satisfying `|f x - f y| ≤ c i` whenever `x, y`
    differ only at coordinate `i` (`c i > 0`), with `μ_f = E[f(X)]` and `V = ∑ i, (c i)²`, for
    every `t > 0`:
    1. `(prodMeasure p {x | t ≤ f x - μ_f}).toReal ≤ exp (-2 t² / V)`,
    2. `(prodMeasure p {x | t ≤ |f x - μ_f|}).toReal ≤ 2 * exp (-2 t² / V)`. -/
theorem mcdiarmid_inequality [∀ i, Nonempty (α i)]
    {p : ∀ i, α i → ℝ} (hp_nn : ∀ i a, 0 ≤ p i a) (hp_sum : ∀ i, ∑ a : α i, p i a = 1)
    (f : (∀ i, α i) → ℝ) (c : Fin n → ℝ) (hc_pos : ∀ i, 0 < c i)
    (hbdd : ∀ (i : Fin n) (x y : ∀ j, α j), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i)
    {t : ℝ} (ht : 0 < t) (hn : 1 ≤ n) :
    letI : MeasurableSpace (∀ i, α i) := ⊤
    let μf := ∑ y : (∀ i, α i), prodWeight p y * f y
    let V := ∑ i : Fin n, (c i) ^ 2
    (prodMeasure p {x | t ≤ f x - μf}).toReal ≤ Real.exp (-2 * t ^ 2 / V) ∧
    (prodMeasure p {x | t ≤ |f x - μf|}).toReal ≤ 2 * Real.exp (-2 * t ^ 2 / V) := by
  let _ : MeasurableSpace (∀ i, α i) := ⊤
  have _ : IsProbabilityMeasure (prodMeasure p) := prodMeasure_isProbability hp_nn hp_sum
  have hmart := doobExposure_isMartingale hp_nn hp_sum f
  let cNat : ℕ → ℝ := fun k => if hk : k < n then c ⟨k, hk⟩ else 1
  let A : ℕ → (∀ i, α i) → ℝ := fun k x =>
    if hk : k < n then
      Finset.univ.inf' Finset.univ_nonempty
        (fun u : α ⟨k, hk⟩ => doobExposure p f (k + 1) (Function.update x ⟨k, hk⟩ u) - doobExposure p f k x)
    else 0
  have hA_meas : ∀ k < n, Measurable[prefixFilt n α k] (A k) := fun k hk => by
    refine measurable_prefixFilt_of_depends_prefix fun x x' hpre => ?_
    simp only [A, hk, ↓reduceDIte]
    refine congrArg (Finset.univ.inf' Finset.univ_nonempty) (funext fun u => ?_)
    congr 1
    · refine doobExposure_eq_of_prefix p f (k + 1) fun i hi => ?_
      by_cases hik : i = ⟨k, hk⟩
      · subst hik; simp
      · rw [Function.update_of_ne hik, Function.update_of_ne hik]
        have hlt : i.1 < k := by
          have hne : i.1 ≠ k := fun h => hik (Fin.ext h)
          omega
        exact hpre i hlt
    · exact doobExposure_eq_of_prefix p f k hpre
  have hA_bdd : ∀ k < n, ∃ M : ℝ, ∀ x, |A k x| ≤ M := fun k _ => by
    refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun x => |A k x|), fun x => ?_⟩
    exact Finset.le_sup' (fun x => |A k x|) (Finset.mem_univ x)
  have hdiff_lo : ∀ k < n, ∀ x, A k x ≤ doobExposure p f (k + 1) x - doobExposure p f k x := fun k hk x => by
    simp only [A, hk, ↓reduceDIte]
    have hle := Finset.inf'_le (f := fun u : α ⟨k, hk⟩ =>
      doobExposure p f (k + 1) (Function.update x ⟨k, hk⟩ u) - doobExposure p f k x)
      (Finset.mem_univ (x ⟨k, hk⟩))
    rwa [Function.update_eq_self] at hle
  have hdiff_hi : ∀ k < n, ∀ x, doobExposure p f (k + 1) x - doobExposure p f k x ≤ A k x + cNat k := fun k hk x => by
    simp only [A, cNat, hk, ↓reduceDIte]
    obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun u : α ⟨k, hk⟩ => doobExposure p f (k + 1) (Function.update x ⟨k, hk⟩ u) - doobExposure p f k x)
    rw [hu₀]
    have hosc := doobExposure_update_osc hp_nn hp_sum hbdd hk x (x ⟨k, hk⟩) u₀
    rw [Function.update_eq_self] at hosc
    linarith [(abs_le.mp hosc).2]
  have haz := azuma_hoeffding_asymmetric hmart n A cNat
    (fun k hk => by simp only [cNat, hk, ↓reduceDIte]; exact hc_pos ⟨k, hk⟩)
    hA_meas hA_bdd hdiff_lo hdiff_hi ht hn
  have hV_eq : ∑ k ∈ Finset.range n, (cNat k) ^ 2 = ∑ i : Fin n, (c i) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => by simp [cNat, i.2]
  have hset1 : {x : ∀ i, α i | t ≤ doobExposure p f n x - doobExposure p f 0 x} =
      {x | t ≤ f x - ∑ y, prodWeight p y * f y} := by
    ext x; simp only [Set.mem_ofPred_eq, doobExposure_full, doobExposure_zero]
  have hset2 : {x : ∀ i, α i | t ≤ |doobExposure p f n x - doobExposure p f 0 x|} =
      {x | t ≤ |f x - ∑ y, prodWeight p y * f y|} := by
    ext x; simp only [Set.mem_ofPred_eq, doobExposure_full, doobExposure_zero]
  simpa only [hV_eq, hset1, hset2] using haz

end McDiarmid

end AzumaMcDiarmidConcentration
