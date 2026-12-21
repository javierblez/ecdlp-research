import Mathlib

/-!
# Fejér Approximation (1904), Weyl's Equidistribution Criterion (1916), & Kronecker Density (1884)

A 100%-from-scratch Lean 4 + Mathlib formalization of uniform distribution modulo 1:

1. **Additive Circle Character `e(t) = exp(2π i t)`** (`norm_eChar_sub_one`, `norm_eChar_sub_le`,
   `intervalIntegral_eChar`): Exact chord-sine identity, Lipschitz bound, and Fourier orthogonality.
2. **Fejér Kernel & Uniform Trigonometric Approximation (1904)** (`fejerKernel_eq_trig_sum`,
   `intervalIntegral_fejerKernel`, `fejerKernel_le_on_Icc`, `fejer_uniform_approx_periodic`):
   Nonnegative Fejér kernel `K_M(t) = (1 / (M + 1)) * ‖∑_{k=0}^M e(k t)‖²`, unit integral,
   uniform tail decay on `[δ, 1 - δ]`, and uniform approximation of every continuous 1-periodic
   real function by trigonometric polynomials preserving the zeroth Fourier coefficient `∫_0^1 f`.
3. **Weyl's Equidistribution Criterion (1916)** (`tendsto_avg_continuous_periodic_of_weyl`,
   `weyl_equidistribution_criterion`): Full equivalence between equidistribution mod 1 of
   `x : ℕ → ℝ` and vanishing of all nonzero Weyl exponential sums `(1 / N) ∑_{n < N} e(h x_n) → 0`.
4. **Weyl–Kronecker Irrational Rotation (1916) & Kronecker Density (1884)**
   (`weyl_irrational_rotation`, `kronecker_density_irrational`): Equidistribution mod 1 of
   `n ↦ n * α + β` for every irrational `α`, and density of `{Int.fract (n * α) | n ≥ N₀}` in `[0, 1]`.
-/

open Filter Topology MeasureTheory

namespace FejerWeylCriterion

/-! ## Section 1: Additive Character `e(t) = exp(2π i t)` & Basic Bounds -/

/-- Additive circle character `e(t) = exp(2π i t)`. -/
noncomputable def eChar (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

lemma eChar_zero : eChar 0 = 1 := by simp [eChar]

lemma eChar_add (s t : ℝ) : eChar (s + t) = eChar s * eChar t := by
  unfold eChar; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma eChar_neg_eq_conj (t : ℝ) : eChar (-t) = starRingEnd ℂ (eChar t) := by
  unfold eChar
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]

lemma norm_eChar (t : ℝ) : ‖eChar t‖ = 1 := by
  unfold eChar
  rw [show 2 * ↑Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma eChar_int (k : ℤ) : eChar (k : ℝ) = 1 := by
  unfold eChar
  rw [show 2 * ↑Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) by
      push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma eChar_add_int (t : ℝ) (k : ℤ) : eChar (t + k) = eChar t := by
  rw [eChar_add, eChar_int, mul_one]

lemma eChar_eq_one_iff (t : ℝ) : eChar t = 1 ↔ ∃ k : ℤ, t = (k : ℝ) := by
  unfold eChar
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have ht : (t : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ h2pi
      simpa [mul_comm, mul_left_comm, mul_assoc] using hk
    exact ⟨k, by exact_mod_cast ht⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

lemma continuous_eChar : Continuous eChar :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

lemma norm_eChar_sub_one (t : ℝ) : ‖eChar t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  have hfac : eChar t - 1 = eChar (t / 2) * (eChar (t / 2) - eChar (-(t / 2))) := by
    rw [mul_sub, ← eChar_add, ← eChar_add]
    have h1 : t / 2 + t / 2 = t := by ring
    have h2 : t / 2 + -(t / 2) = 0 := by ring
    rw [h1, h2, eChar_zero]
  have hsin : eChar (t / 2) - eChar (-(t / 2)) = 2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
    unfold eChar
    have ha : 2 * ↑Real.pi * Complex.I * ((t / 2 : ℝ) : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hb : 2 * ↑Real.pi * Complex.I * ((-(t / 2) : ℝ) : ℂ) = ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  rw [hfac, hsin, norm_mul, norm_eChar, one_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma norm_eChar_sub_le (s t : ℝ) : ‖eChar s - eChar t‖ ≤ 2 * Real.pi * |s - t| := by
  have hfac : eChar s - eChar t = eChar t * (eChar (s - t) - 1) := by
    rw [mul_sub, mul_one, ← eChar_add, add_sub_cancel]
  rw [hfac, norm_mul, norm_eChar, one_mul, norm_eChar_sub_one]
  have hsin := Real.abs_sin_le_abs (x := Real.pi * (s - t))
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
  linarith

lemma intervalIntegral_eChar (m : ℤ) :
    ∫ t in (0 : ℝ)..1, eChar ((m : ℝ) * t) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp [eChar]
  · simp only [hm, ↓reduceIte]
    let c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun t => eChar ((m : ℝ) * t) / c
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (eChar ((m : ℝ) * t)) t := fun t _ => by
      dsimp only [F, eChar]
      have harg : HasDerivAt (fun u : ℝ => 2 * ↑Real.pi * Complex.I * (((m : ℝ) * u : ℝ) : ℂ)) c t := by
        have hlin : (fun u : ℝ => 2 * ↑Real.pi * Complex.I * (((m : ℝ) * u : ℝ) : ℂ)) =
            fun u : ℝ => c * (u : ℂ) := by
          funext u; dsimp only [c]; push_cast; ring
        rw [hlin]
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have hexp : HasDerivAt (fun u : ℝ => Complex.exp (2 * ↑Real.pi * Complex.I * (((m : ℝ) * u : ℝ) : ℂ)))
          (Complex.exp (2 * ↑Real.pi * Complex.I * (((m : ℝ) * t : ℝ) : ℂ)) * c) t :=
        harg.cexp
      convert hexp.div_const c using 1
      rw [mul_div_cancel_right₀ _ hc]
    have hcont : IntervalIntegrable (fun t : ℝ => eChar ((m : ℝ) * t)) volume 0 1 :=
      (continuous_eChar.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont]
    dsimp only [F]
    rw [mul_one, mul_zero, eChar_int m, eChar_zero, sub_self]

/-! ## Section 2: Fejér Kernel & Uniform Trigonometric Approximation (1904) -/

private lemma periodic_add_int {α : Type*} {f : ℝ → α} (hf : ∀ t, f (t + 1) = f t) (k : ℤ) (t : ℝ) :
    f (t + (k : ℝ)) = f t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show t + (((n : ℤ) + 1 : ℤ) : ℝ) = (t + ((n : ℤ) : ℝ)) + 1 by push_cast; ring, hf, ih]
  | pred n ih =>
    have h1 := hf (t + (((-(n : ℤ) - 1 : ℤ) : ℝ)))
    rw [← h1, show t + (((-(n : ℤ) - 1 : ℤ) : ℝ)) + 1 = t + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring]
    exact ih

private lemma intervalIntegral_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℂ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  have hsum_int : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) volume a b) →
      IntervalIntegrable (fun u => ∑ i ∈ t, f i u) volume a b := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp [intervalIntegrable_const]
    | insert y r hyr ihr =>
      intro hr
      have h1 : (fun u => ∑ i ∈ insert y r, f i u) = fun u => f y u + ∑ i ∈ r, f i u :=
        funext fun u => Finset.sum_insert hyr
      rw [h1]
      exact (hr y (Finset.mem_insert_self _ _)).add
        (ihr fun i hi => hr i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    have hx : IntervalIntegrable (f x) volume a b := hf x (Finset.mem_insert_self _ _)
    have hs : ∀ i ∈ s, IntervalIntegrable (f i) volume a b := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun t => ∑ i ∈ insert x s, f i t) = fun t => f x t + ∑ i ∈ s, f i t :=
      funext fun t => Finset.sum_insert hxs
    rw [heq, intervalIntegral.integral_add hx (hsum_int s hs), ih hs, Finset.sum_insert hxs]

private lemma tendsto_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ → ℂ) (l : ι → ℂ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun N => ∑ i ∈ s, f i N) atTop (nhds (∑ i ∈ s, l i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    have heq : (fun N => ∑ i ∈ insert x s, f i N) = fun N => f x N + ∑ i ∈ s, f i N :=
      funext fun N => Finset.sum_insert hxs
    rw [heq, Finset.sum_insert hxs]
    exact (hf x (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Nonnegative Fejér kernel `K_M(t) = (1 / (M + 1)) * ‖∑_{k=0}^M e(k t)‖²`. -/
noncomputable def fejerKernel (M : ℕ) (t : ℝ) : ℝ :=
  (1 / ((M + 1 : ℕ) : ℝ)) * ‖∑ k ∈ Finset.range (M + 1), eChar ((k : ℝ) * t)‖ ^ 2

lemma fejerKernel_nonneg (M : ℕ) (t : ℝ) : 0 ≤ fejerKernel M t := by
  unfold fejerKernel; positivity

lemma continuous_fejerKernel (M : ℕ) : Continuous (fejerKernel M) := by
  unfold fejerKernel
  have hsum : Continuous (fun t : ℝ => ∑ k ∈ Finset.range (M + 1), eChar ((k : ℝ) * t)) := by
    have hgen : ∀ n : ℕ, Continuous (fun t : ℝ => ∑ k ∈ Finset.range n, eChar ((k : ℝ) * t)) := by
      intro n
      induction n with
      | zero => simpa using continuous_const
      | succ r ihr =>
        have heq : (fun t : ℝ => ∑ k ∈ Finset.range (r + 1), eChar ((k : ℝ) * t)) =
            fun t => (∑ k ∈ Finset.range r, eChar ((k : ℝ) * t)) + eChar ((r : ℝ) * t) :=
          funext fun t => Finset.sum_range_succ _ r
        rw [heq]
        exact ihr.add (continuous_eChar.comp (continuous_const.mul continuous_id))
    exact hgen (M + 1)
  exact continuous_const.mul (hsum.norm.pow 2)

/-- Exact Fourier expansion: `K_M(t) = ∑_{m = -M}^M (1 - |m| / (M + 1)) * e(m t)`. -/
theorem fejerKernel_eq_trig_sum (M : ℕ) (t : ℝ) :
    ((fejerKernel M t : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ((1 - |(m : ℝ)| / ((M + 1 : ℕ) : ℝ) : ℝ) : ℂ) * eChar ((m : ℝ) * t) := by
  have hnormSq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold fejerKernel
  rw [Complex.ofReal_mul, hnormSq, map_sum]
  have hprod : (∑ k ∈ Finset.range (M + 1), eChar ((k : ℝ) * t)) *
      (∑ j ∈ Finset.range (M + 1), (starRingEnd ℂ) (eChar ((j : ℝ) * t))) =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ((((M + 1 : ℕ) : ℝ) - |(m : ℝ)| : ℝ) : ℂ) * eChar ((m : ℝ) * t) := by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hterm : ∀ k j : ℕ, eChar ((k : ℝ) * t) * (starRingEnd ℂ) (eChar ((j : ℝ) * t)) =
        eChar ((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * t) := fun k j => by
      rw [← eChar_neg_eq_conj, ← eChar_add]; congr 1; push_cast; ring
    simp_rw [hterm]
    rw [← Finset.sum_product']
    have hfiber : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ((Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
          (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = m)).card =
        M + 1 - m.natAbs := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      by_cases h0 : 0 ≤ m
      · lift m to ℕ using h0
        have hbij : (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
            (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = (m : ℤ)) =
            (Finset.range (M + 1 - m)).image (fun j => (j + m, j)) := by
          ext ⟨k, j⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
            Prod.mk.injEq]
          exact ⟨fun ⟨⟨hk, hj⟩, hdiff⟩ => ⟨j, by omega, by omega, rfl⟩,
            fun ⟨j', hj', h1, h2⟩ => ⟨⟨by omega, by omega⟩, by omega⟩⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
            Finset.card_range, Int.natAbs_natCast]
      · push Not at h0
        have hm' : 0 ≤ -m := by omega
        lift -m to ℕ using hm' with d hd
        have hbij : (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
            (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = m) =
            (Finset.range (M + 1 - d)).image (fun k => (k, k + d)) := by
          ext ⟨k, j⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
            Prod.mk.injEq]
          exact ⟨fun ⟨⟨hk, hj⟩, hdiff⟩ => ⟨k, by omega, rfl, by omega⟩,
            fun ⟨k', hk', h1, h2⟩ => ⟨⟨by omega, by omega⟩, by omega⟩⟩
        have habs : m.natAbs = d := by omega
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
            Finset.card_range, habs]
    have hmaps : ∀ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
        (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      intro ⟨k, j⟩ hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      rw [Finset.mem_Icc]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hconst : ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
        (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = m),
        eChar ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t) =
        ∑ _p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
          (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = m), eChar ((m : ℝ) * t) :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [hconst, Finset.sum_const, hfiber m hm, nsmul_eq_mul]
    congr 1
    have hle : m.natAbs ≤ M + 1 := by rw [Finset.mem_Icc] at hm; omega
    have habs_cast : (m.natAbs : ℝ) = |(m : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [Nat.cast_sub hle]
    push_cast
    rw [← habs_cast]; push_cast; rfl
  rw [hprod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_assoc]
  congr 1
  have hMne : (((M + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  push_cast
  field_simp [hMne]

/-- The Fejér kernel has unit integral over `[0, 1]`. -/
lemma intervalIntegral_fejerKernel (M : ℕ) :
    ∫ t in (0 : ℝ)..1, fejerKernel M t = 1 := by
  have hC : ((∫ t in (0 : ℝ)..1, fejerKernel M t : ℝ) : ℂ) = 1 := by
    rw [← intervalIntegral.integral_ofReal]
    have heq : (fun t : ℝ => (fejerKernel M t : ℂ)) =
        fun t => ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ((1 - |(m : ℝ)| / ((M + 1 : ℕ) : ℝ) : ℝ) : ℂ) * eChar ((m : ℝ) * t) :=
      funext fun t => fejerKernel_eq_trig_sum M t
    rw [heq, intervalIntegral_finset_sum' (Finset.Icc (-(M : ℤ)) (M : ℤ))
      (fun m t => ((1 - |(m : ℝ)| / ((M + 1 : ℕ) : ℝ) : ℝ) : ℂ) * eChar ((m : ℝ) * t)) 0 1
      fun m _ => (continuous_const.mul (continuous_eChar.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1]
    rw [Finset.sum_eq_single (0 : ℤ)]
    · rw [intervalIntegral.integral_const_mul, intervalIntegral_eChar 0]; simp
    · intro m _ hm
      rw [intervalIntegral.integral_const_mul, intervalIntegral_eChar m]; simp [hm]
    · intro hnot
      exact (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim
  exact_mod_cast hC

/-- Uniform tail decay of the Fejér kernel on `[δ, 1 - δ]`. -/
lemma fejerKernel_le_on_Icc (M : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {t : ℝ} (ht1 : δ ≤ t) (ht2 : t ≤ 1 - δ) :
    fejerKernel M t ≤ 1 / (((M + 1 : ℕ) : ℝ) * (Real.sin (Real.pi * δ)) ^ 2) := by
  have hsin_pos : 0 < Real.sin (Real.pi * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsin_le : Real.sin (Real.pi * δ) ≤ Real.sin (Real.pi * t) := by
    rcases le_or_gt t (1 / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    · conv_rhs => rw [← Real.sin_pi_sub]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hnorm_ge : 2 * Real.sin (Real.pi * δ) ≤ ‖eChar t - 1‖ := by
    rw [norm_eChar_sub_one, abs_of_pos (lt_of_lt_of_le hsin_pos hsin_le)]; linarith
  have hgeom : (∑ k ∈ Finset.range (M + 1), eChar ((k : ℝ) * t)) * (eChar t - 1) =
      eChar (((M + 1 : ℕ) : ℝ) * t) - 1 := by
    have hpow : ∀ k : ℕ, eChar ((k : ℝ) * t) = (eChar t) ^ k := fun k => by
      induction k with
      | zero => simp [eChar]
      | succ r ihr => rw [pow_succ, ← ihr, ← eChar_add]; congr 1; push_cast; ring
    simp_rw [hpow]; rw [geom_sum_mul, ← hpow (M + 1)]
  have hsum_le : ‖∑ k ∈ Finset.range (M + 1), eChar ((k : ℝ) * t)‖ ≤ 1 / Real.sin (Real.pi * δ) := by
    have hmul : ‖∑ k ∈ Finset.range (M + 1), eChar ((k : ℝ) * t)‖ * ‖eChar t - 1‖ ≤ 2 := by
      rw [← norm_mul, hgeom]
      calc ‖eChar (((M + 1 : ℕ) : ℝ) * t) - 1‖
          ≤ ‖eChar (((M + 1 : ℕ) : ℝ) * t)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_eChar, norm_one]; norm_num
    rw [le_div_iff₀ hsin_pos]
    have h2 : ‖∑ k ∈ Finset.range (M + 1), eChar ((k : ℝ) * t)‖ * (2 * Real.sin (Real.pi * δ)) ≤ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hnorm_ge (norm_nonneg _)) hmul
    linarith
  unfold fejerKernel
  have hsq : ‖∑ k ∈ Finset.range (M + 1), eChar ((k : ℝ) * t)‖ ^ 2 ≤
      (1 / Real.sin (Real.pi * δ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
  calc (1 / ((M + 1 : ℕ) : ℝ)) * ‖∑ k ∈ Finset.range (M + 1), eChar ((k : ℝ) * t)‖ ^ 2
      ≤ (1 / ((M + 1 : ℕ) : ℝ)) * (1 / Real.sin (Real.pi * δ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / (((M + 1 : ℕ) : ℝ) * (Real.sin (Real.pi * δ)) ^ 2) := by
        rw [div_pow, one_pow, one_div_mul_one_div]

private lemma intervalIntegral_periodic_sub
    {g : ℝ → ℂ} (hg_cont : Continuous g) (hg_per : ∀ t, g (t + 1) = g t) (x : ℝ) :
    ∫ t in (0 : ℝ)..1, g (x - t) = ∫ u in (0 : ℝ)..1, g u := by
  have hrefl : ∫ t in (0 : ℝ)..1, g (x - t) = ∫ u in (x - 1)..x, g u := by
    simpa only [sub_zero] using intervalIntegral.integral_comp_sub_left g x (a := (0 : ℝ)) (b := 1)
  rw [hrefl]
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 0 (x - 1)) (hg_cont.intervalIntegrable (μ := volume) (x - 1) x)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 0 1) (hg_cont.intervalIntegrable (μ := volume) 1 x)
  have hcomp : ∫ u in (1 : ℝ)..x, g u = ∫ u in (0 : ℝ)..(x - 1), g u := by
    have hc := intervalIntegral.integral_comp_add_right g 1 (a := (0 : ℝ)) (b := x - 1)
    have heq : (fun u => g (u + 1)) = g := funext hg_per
    rw [heq, zero_add, sub_add_cancel] at hc
    exact hc.symm
  have heq_sum : (∫ u in (0 : ℝ)..(x - 1), g u) + (∫ u in (x - 1)..x, g u) =
      (∫ u in (0 : ℝ)..1, g u) + (∫ u in (0 : ℝ)..(x - 1), g u) := by
    rw [h1, ← hcomp, h2]
  exact add_right_cancel (by rw [add_comm] at heq_sum; exact heq_sum)

/-- **Fejér's Uniform Trigonometric Approximation Theorem (1904)** (100% from scratch):
    Every continuous 1-periodic real function `f` is uniformly approximated within `ε` by
    a real trigonometric polynomial whose zeroth coefficient equals `∫_0^1 f`. -/
theorem fejer_uniform_approx_periodic {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : ∀ t, f (t + 1) = f t) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (c : ℤ → ℂ),
      c 0 = ((∫ u in (0 : ℝ)..1, f u : ℝ) : ℂ) ∧
      ∀ x : ℝ, |f x - (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c m * eChar ((m : ℝ) * x)).re| < ε := by
  have hf_bdd : ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, |f x| ≤ B := by
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
      hf_cont.abs.continuousOn
    refine ⟨|f x₀| + 1, by positivity, fun x => ?_⟩
    have hfx : f x = f (Int.fract x) := by
      have h := periodic_add_int hf_per ⌊x⌋ (Int.fract x)
      rw [show Int.fract x + (⌊x⌋ : ℝ) = x by rw [Int.fract]; ring] at h
      exact h
    rw [hfx]
    have hmax : |f (Int.fract x)| ≤ |f x₀| := hx₀ ⟨Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩
    linarith
  obtain ⟨B, hB_pos, hB⟩ := hf_bdd
  have hf_ucont : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ ∀ x y : ℝ, |x - y| ≤ δ → |f x - f y| ≤ ε / 3 := by
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous (hf_cont.continuousOn (s := Set.Icc (-1 : ℝ) 2))
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := huc (ε / 3) (by positivity)
    let δ : ℝ := min (δ₀ / 2) (1 / 4)
    refine ⟨δ, by positivity, min_le_right _ _, fun x y hxy => ?_⟩
    let x' := Int.fract x
    let y' := y - (⌊x⌋ : ℝ)
    have hfx : f x = f x' := by
      have := periodic_add_int hf_per ⌊x⌋ x'
      rw [show x' + (⌊x⌋ : ℝ) = x by dsimp only [x']; rw [Int.fract]; ring] at this; exact this
    have hfy : f y = f y' := by
      have := periodic_add_int hf_per ⌊x⌋ y'
      rw [show y' + (⌊x⌋ : ℝ) = y by dsimp only [y']; ring] at this; exact this
    have hdiff : x' - y' = x - y := by dsimp only [x', y']; rw [Int.fract]; ring
    have hx'_mem : x' ∈ Set.Icc (-1 : ℝ) 2 := ⟨by linarith [Int.fract_nonneg x], by linarith [Int.fract_lt_one x]⟩
    have hy'_mem : y' ∈ Set.Icc (-1 : ℝ) 2 := by
      have h2 := abs_le.mp (show |x' - y'| ≤ 1 / 4 by rw [hdiff]; exact le_trans hxy (min_le_right _ _))
      exact ⟨by linarith [Int.fract_nonneg x], by linarith [Int.fract_lt_one x]⟩
    have hdist : dist x' y' < δ₀ := by
      rw [Real.dist_eq, hdiff]
      exact lt_of_le_of_lt (le_trans hxy (min_le_left _ _)) (by linarith)
    rw [hfx, hfy]
    exact le_of_lt (by simpa [Real.dist_eq] using hδ₀_spec x' hx'_mem y' hy'_mem hdist)
  obtain ⟨δ, hδ_pos, hδ_le, hδ_uc⟩ := hf_ucont
  have hsin_pos : 0 < Real.sin (Real.pi * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  obtain ⟨M, hM⟩ := exists_nat_gt (6 * B / (ε * (Real.sin (Real.pi * δ)) ^ 2))
  let c : ℤ → ℂ := fun m =>
    ((1 - |(m : ℝ)| / ((M + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
      ∫ u in (0 : ℝ)..1, ((f u : ℝ) : ℂ) * eChar (-((m : ℝ) * u))
  refine ⟨M, c, ?_, fun x => ?_⟩
  · simp [c, eChar, intervalIntegral.integral_ofReal]
  · have hconv_eq : (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c m * eChar ((m : ℝ) * x)).re =
        ∫ t in (0 : ℝ)..1, f (x - t) * fejerKernel M t := by
      have hC_eq : ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c m * eChar ((m : ℝ) * x) =
          ((∫ t in (0 : ℝ)..1, f (x - t) * fejerKernel M t : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
        have hfn : (fun t : ℝ => ((f (x - t) * fejerKernel M t : ℝ) : ℂ)) =
            fun t => ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              ((1 - |(m : ℝ)| / ((M + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
                (((f (x - t) : ℝ) : ℂ) * eChar ((m : ℝ) * t)) := by
          funext t
          rw [Complex.ofReal_mul, fejerKernel_eq_trig_sum M t, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [hfn, intervalIntegral_finset_sum' (Finset.Icc (-(M : ℤ)) (M : ℤ))
          (fun m t => ((1 - |(m : ℝ)| / ((M + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            (((f (x - t) : ℝ) : ℂ) * eChar ((m : ℝ) * t))) 0 1 fun m _ =>
          (continuous_const.mul ((Complex.continuous_ofReal.comp (hf_cont.comp (continuous_const.sub continuous_id))).mul
            (continuous_eChar.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [intervalIntegral.integral_const_mul]
        dsimp only [c]
        rw [mul_assoc]
        congr 1
        have hper_m : Continuous (fun u : ℝ => ((f u : ℝ) : ℂ) * eChar (-((m : ℝ) * u))) ∧
            ∀ u : ℝ, ((f (u + 1) : ℝ) : ℂ) * eChar (-((m : ℝ) * (u + 1))) =
              ((f u : ℝ) : ℂ) * eChar (-((m : ℝ) * u)) := by
          refine ⟨(Complex.continuous_ofReal.comp hf_cont).mul
              (continuous_eChar.comp (continuous_const.mul continuous_id).neg), fun u => ?_⟩
          rw [hf_per u]; congr 1
          rw [show -((m : ℝ) * (u + 1)) = -((m : ℝ) * u) + ((-m : ℤ) : ℝ) by push_cast; ring, eChar_add_int]
        rw [← intervalIntegral_periodic_sub hper_m.1 hper_m.2 x, ← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [mul_assoc, ← eChar_add]; congr 2; ring
      rw [hC_eq, Complex.ofReal_re]
    rw [hconv_eq]
    have hdiff_int : f x - ∫ t in (0 : ℝ)..1, f (x - t) * fejerKernel M t =
        ∫ t in (0 : ℝ)..1, (f x - f (x - t)) * fejerKernel M t := by
      have hfK_cont : Continuous (fun t => f (x - t) * fejerKernel M t) :=
        (hf_cont.comp (continuous_const.sub continuous_id)).mul (continuous_fejerKernel M)
      have hconstK_cont : Continuous (fun t => f x * fejerKernel M t) :=
        continuous_const.mul (continuous_fejerKernel M)
      have h1 : f x = ∫ t in (0 : ℝ)..1, f x * fejerKernel M t := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral_fejerKernel M, mul_one]
      conv_lhs => rw [h1]
      rw [← intervalIntegral.integral_sub (hconstK_cont.intervalIntegrable 0 1)
          (hfK_cont.intervalIntegrable 0 1)]
      exact intervalIntegral.integral_congr fun t _ => by ring
    rw [hdiff_int]
    have hcont_abs : Continuous (fun t : ℝ => |f x - f (x - t)| * fejerKernel M t) :=
      ((continuous_const.sub (hf_cont.comp (continuous_const.sub continuous_id))).abs).mul (continuous_fejerKernel M)
    have hstep1 : |∫ t in (0 : ℝ)..1, (f x - f (x - t)) * fejerKernel M t| ≤
        ∫ t in (0 : ℝ)..1, |f x - f (x - t)| * fejerKernel M t := by
      calc |∫ t in (0 : ℝ)..1, (f x - f (x - t)) * fejerKernel M t|
          ≤ ∫ t in (0 : ℝ)..1, |(f x - f (x - t)) * fejerKernel M t| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num : (0 : ℝ) ≤ 1)
        _ = ∫ t in (0 : ℝ)..1, |f x - f (x - t)| * fejerKernel M t :=
            intervalIntegral.integral_congr fun t _ => by rw [abs_mul, abs_of_nonneg (fejerKernel_nonneg M t)]
    have hsplit : ∫ t in (0 : ℝ)..1, |f x - f (x - t)| * fejerKernel M t =
        (∫ t in (0 : ℝ)..δ, |f x - f (x - t)| * fejerKernel M t) +
        (∫ t in δ..(1 - δ), |f x - f (x - t)| * fejerKernel M t) +
        (∫ t in (1 - δ)..1, |f x - f (x - t)| * fejerKernel M t) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_abs.intervalIntegrable (μ := volume) 0 δ) (hcont_abs.intervalIntegrable (μ := volume) δ (1 - δ))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_abs.intervalIntegrable (μ := volume) 0 (1 - δ)) (hcont_abs.intervalIntegrable (μ := volume) (1 - δ) 1)
      linarith
    have hI1 : ∫ t in (0 : ℝ)..δ, |f x - f (x - t)| * fejerKernel M t ≤
        (ε / 3) * ∫ t in (0 : ℝ)..δ, fejerKernel M t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (le_of_lt hδ_pos)
        (hcont_abs.intervalIntegrable 0 δ)
        ((continuous_const.mul (continuous_fejerKernel M)).intervalIntegrable 0 δ) fun t ht =>
        mul_le_mul_of_nonneg_right
          (hδ_uc x (x - t) (by rw [sub_sub_cancel, abs_of_nonneg ht.1]; exact ht.2))
          (fejerKernel_nonneg M t)
    have hI3 : ∫ t in (1 - δ)..1, |f x - f (x - t)| * fejerKernel M t ≤
        (ε / 3) * ∫ t in (1 - δ)..1, fejerKernel M t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith)
        (hcont_abs.intervalIntegrable (1 - δ) 1)
        ((continuous_const.mul (continuous_fejerKernel M)).intervalIntegrable (1 - δ) 1) fun t ht => ?_
      have hfshift : f (x - t) = f (x + (1 - t)) := by
        rw [show x + (1 - t) = (x - t) + 1 by ring, hf_per]
      exact mul_le_mul_of_nonneg_right (by
        rw [hfshift]
        exact hδ_uc x (x + (1 - t)) (by
          rw [show x - (x + (1 - t)) = -(1 - t) by ring, abs_neg, abs_of_nonneg (by linarith [ht.2])]
          linarith [ht.1])) (fejerKernel_nonneg M t)
    have hI2 : ∫ t in δ..(1 - δ), |f x - f (x - t)| * fejerKernel M t ≤ ε / 3 := by
      have hC_bound : ∀ t ∈ Set.Icc δ (1 - δ),
          |f x - f (x - t)| * fejerKernel M t ≤
            (2 * B) / (((M + 1 : ℕ) : ℝ) * (Real.sin (Real.pi * δ)) ^ 2) := fun t ht => by
        have hfb : |f x - f (x - t)| ≤ 2 * B :=
          le_trans (abs_sub _ _) (by linarith [hB x, hB (x - t)])
        have hKb := fejerKernel_le_on_Icc M hδ_pos (by linarith) ht.1 ht.2
        calc |f x - f (x - t)| * fejerKernel M t
            ≤ (2 * B) * (1 / (((M + 1 : ℕ) : ℝ) * (Real.sin (Real.pi * δ)) ^ 2)) :=
              mul_le_mul hfb hKb (fejerKernel_nonneg M t) (by positivity)
          _ = (2 * B) / (((M + 1 : ℕ) : ℝ) * (Real.sin (Real.pi * δ)) ^ 2) := by ring
      have hle := intervalIntegral.integral_mono_on (by linarith)
        (hcont_abs.intervalIntegrable (μ := volume) δ (1 - δ)) intervalIntegrable_const hC_bound
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hval_le : (2 * B) / (((M + 1 : ℕ) : ℝ) * (Real.sin (Real.pi * δ)) ^ 2) ≤ ε / 3 := by
        rw [div_le_iff₀ (by positivity)]
        have hM1 : 6 * B / (ε * (Real.sin (Real.pi * δ)) ^ 2) < ((M + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        have hM2 := (div_lt_iff₀ (by positivity)).mp hM1
        nlinarith
      calc ∫ t in δ..(1 - δ), |f x - f (x - t)| * fejerKernel M t
          ≤ (1 - δ - δ) * ((2 * B) / (((M + 1 : ℕ) : ℝ) * (Real.sin (Real.pi * δ)) ^ 2)) := hle
        _ ≤ 1 * (ε / 3) := mul_le_mul (by linarith) hval_le (by positivity) (by norm_num)
        _ = ε / 3 := one_mul _
    have hK_sum : (∫ t in (0 : ℝ)..δ, fejerKernel M t) + (∫ t in (1 - δ)..1, fejerKernel M t) ≤ 1 := by
      have hmid_nn : 0 ≤ ∫ t in δ..(1 - δ), fejerKernel M t :=
        intervalIntegral.integral_nonneg (by linarith) fun t _ => fejerKernel_nonneg M t
      have hs1 := intervalIntegral.integral_add_adjacent_intervals
        ((continuous_fejerKernel M).intervalIntegrable (μ := volume) 0 δ)
        ((continuous_fejerKernel M).intervalIntegrable (μ := volume) δ (1 - δ))
      have hs2 := intervalIntegral.integral_add_adjacent_intervals
        ((continuous_fejerKernel M).intervalIntegrable (μ := volume) 0 (1 - δ))
        ((continuous_fejerKernel M).intervalIntegrable (μ := volume) (1 - δ) 1)
      linarith [intervalIntegral_fejerKernel M]
    have h13 : (ε / 3) * (∫ t in (0 : ℝ)..δ, fejerKernel M t) +
        (ε / 3) * (∫ t in (1 - δ)..1, fejerKernel M t) ≤ ε / 3 := by nlinarith
    linarith

/-! ## Section 3: Weyl's Equidistribution Criterion (1916) -/

/-- A sequence `x : ℕ → ℝ` is equidistributed modulo 1 if the empirical frequency of
    `Int.fract (x n) ∈ [a, b)` converges to `b - a` for every `0 ≤ a < b ≤ 1`. -/
def IsEquidistributed (x : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter (fun n => a ≤ Int.fract (x n) ∧ Int.fract (x n) < b)).card : ℝ) / (N : ℝ))
      atTop (nhds (b - a))

/-- Weyl exponential average `(1 / N) * ∑_{n < N} e(h * x n)`. -/
noncomputable def weylSum (x : ℕ → ℝ) (h : ℤ) (N : ℕ) : ℂ :=
  ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ n ∈ Finset.range N, eChar ((h : ℝ) * x n)

/-- Vanishing of nonzero Weyl sums implies Cesàro averages of continuous 1-periodic functions converge to `∫_0^1 f`. -/
theorem tendsto_avg_continuous_periodic_of_weyl {x : ℕ → ℝ}
    (hweyl : ∀ h : ℤ, h ≠ 0 → Tendsto (weylSum x h) atTop (nhds 0))
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_per : ∀ t, f (t + 1) = f t) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, f (x n))
      atTop (nhds (∫ u in (0 : ℝ)..1, f u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, c, hc0, happrox⟩ := fejer_uniform_approx_periodic hf_cont hf_per (by positivity : 0 < ε / 3)
  let P : ℝ → ℝ := fun t => (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c m * eChar ((m : ℝ) * t)).re
  let nzSet : Finset ℤ := (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0
  have hnz_tend : Tendsto (fun N : ℕ => (∑ m ∈ nzSet, c m * weylSum x m N).re) atTop (nhds 0) := by
    have hC : Tendsto (fun N : ℕ => ∑ m ∈ nzSet, c m * weylSum x m N) atTop (nhds 0) := by
      have hsum : Tendsto (fun N : ℕ => ∑ m ∈ nzSet, c m * weylSum x m N) atTop
          (nhds (∑ m ∈ nzSet, c m * (0 : ℂ))) :=
        tendsto_finset_sum' nzSet _ _ fun m hm => (hweyl m (Finset.ne_of_mem_erase hm)).const_mul (c m)
      simpa using hsum
    simpa only [Function.comp_def, Complex.zero_re] using (Complex.continuous_re.tendsto 0).comp hC
  rw [Metric.tendsto_atTop] at hnz_tend
  obtain ⟨N₀, hN₀⟩ := hnz_tend (ε / 3) (by positivity)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN))
  have hP_avg : (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, P (x n) =
      (∫ u in (0 : ℝ)..1, f u) + (∑ m ∈ nzSet, c m * weylSum x m N).re := by
    have hsplit : ∀ t : ℝ, P t = (∫ u in (0 : ℝ)..1, f u) +
        (∑ m ∈ nzSet, c m * eChar ((m : ℝ) * t)).re := fun t => by
      dsimp only [P, nzSet]
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← Finset.add_sum_erase _ _ h0mem, Complex.add_re]
      congr 1; rw [hc0]; simp [eChar]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_add, ← mul_assoc, one_div_mul_cancel (ne_of_gt hN_pos), one_mul]
    congr 1
    have hre : (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, (∑ m ∈ nzSet, c m * eChar ((m : ℝ) * x n)).re =
        (((1 / (N : ℝ) : ℝ) : ℂ) * ∑ n ∈ Finset.range N, ∑ m ∈ nzSet, c m * eChar ((m : ℝ) * x n)).re := by
      rw [Complex.re_ofReal_mul, Complex.re_sum]
    rw [hre]; congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold weylSum; rw [← Finset.mul_sum]; ring
  have hclose : |(1 / (N : ℝ)) * ∑ n ∈ Finset.range N, f (x n) -
      (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, P (x n)| ≤ ε / 3 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 1 / (N : ℝ))]
    calc (1 / (N : ℝ)) * |∑ n ∈ Finset.range N, (f (x n) - P (x n))|
        ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, |f (x n) - P (x n)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (N : ℝ)) * ∑ _n ∈ Finset.range N, (ε / 3) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => le_of_lt (happrox (x n))) (by positivity)
      _ = ε / 3 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              one_div_mul_cancel (ne_of_gt hN_pos), one_mul]
  have hnz_lt := hN₀ N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq, sub_zero] at hnz_lt
  rw [Real.dist_eq]
  have htri : (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, f (x n) - ∫ u in (0 : ℝ)..1, f u =
      ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N, f (x n) - (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, P (x n)) +
      (∑ m ∈ nzSet, c m * weylSum x m N).re := by linarith [hP_avg]
  rw [htri]
  calc |((1 / (N : ℝ)) * ∑ n ∈ Finset.range N, f (x n) - (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, P (x n)) +
        (∑ m ∈ nzSet, c m * weylSum x m N).re|
      ≤ |(1 / (N : ℝ)) * ∑ n ∈ Finset.range N, f (x n) - (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, P (x n)| +
        |(∑ m ∈ nzSet, c m * weylSum x m N).re| := abs_add_le _ _
    _ < ε / 3 + ε / 3 := by linarith
    _ < ε := by linarith

private noncomputable def innerTrap (a b δ : ℝ) (t : ℝ) : ℝ :=
  max 0 (min 1 (min ((Int.fract t - a) / δ) ((b - Int.fract t) / δ)))

private lemma innerTrap_props {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hδ : 0 < δ) (h2δ : 2 * δ < b - a) :
    Continuous (innerTrap a b δ) ∧
    (∀ t, innerTrap a b δ (t + 1) = innerTrap a b δ t) ∧
    (∀ t, 0 ≤ innerTrap a b δ t) ∧
    (∀ t, innerTrap a b δ t ≤ if a ≤ Int.fract t ∧ Int.fract t < b then 1 else 0) ∧
    (b - a) - 2 * δ ≤ ∫ u in (0 : ℝ)..1, innerTrap a b δ u := by
  let raw : ℝ → ℝ := fun u => max 0 (min 1 (min ((u - a) / δ) ((b - u) / δ)))
  have hraw_cont : Continuous raw :=
    continuous_const.max (continuous_const.min
      (((continuous_id.sub continuous_const).div_const δ).min
       ((continuous_const.sub continuous_id).div_const δ)))
  have hraw_zero_lo : ∀ u, u ≤ a → raw u = 0 := fun u hu => by
    dsimp only [raw]
    exact max_eq_left (le_trans (min_le_right _ _)
      (le_trans (min_le_left _ _) (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hδ))))
  have hraw_zero_hi : ∀ u, b ≤ u → raw u = 0 := fun u hu => by
    dsimp only [raw]
    exact max_eq_left (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hδ))))
  have hraw_0 : raw 0 = 0 := hraw_zero_lo 0 ha
  have hraw_1 : raw 1 = 0 := hraw_zero_hi 1 hb
  have hper : ∀ t, innerTrap a b δ (t + 1) = innerTrap a b δ t := fun t => by
    unfold innerTrap; rw [Int.fract_add_one]
  have hcont : Continuous (innerTrap a b δ) := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases hint : ∃ k : ℤ, t = (k : ℝ)
    · obtain ⟨k, rfl⟩ := hint
      have hval : innerTrap a b δ (k : ℝ) = 0 := by
        change raw (Int.fract (k : ℝ)) = 0; rw [Int.fract_intCast, hraw_0]
      rw [ContinuousAt, hval, Metric.tendsto_nhds_nhds]
      intro η hη
      obtain ⟨r₀, hr₀, hr₀_spec⟩ := (Metric.continuousAt_iff.mp (hraw_cont.continuousAt (x := 0))) η hη
      obtain ⟨r₁, hr₁, hr₁_spec⟩ := (Metric.continuousAt_iff.mp (hraw_cont.continuousAt (x := 1))) η hη
      refine ⟨min (min r₀ r₁) (1 / 2), by positivity, fun s hs => ?_⟩
      rw [Real.dist_eq] at hs ⊢
      rcases le_or_gt (k : ℝ) s with hge | hlt
      · have hfr : Int.fract s = s - (k : ℝ) := by
          have hfl : ⌊s⌋ = k := Int.floor_eq_iff.mpr ⟨hge, by
            have := (abs_lt.mp hs).2; linarith [min_le_right (min r₀ r₁) (1 / 2 : ℝ)]⟩
          rw [Int.fract, hfl]
        change |raw (Int.fract s) - 0| < η
        rw [hfr, ← hraw_0]
        simpa [Real.dist_eq] using hr₀_spec (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
          exact lt_of_lt_of_le (by linarith [(abs_lt.mp hs).2]) (le_trans (min_le_left _ _) (min_le_left _ _)))
      · have hfr : Int.fract s = s - ((k - 1 : ℤ) : ℝ) := by
          have hfl : ⌊s⌋ = k - 1 := Int.floor_eq_iff.mpr ⟨by
            have := (abs_lt.mp hs).1; push_cast; linarith [min_le_right (min r₀ r₁) (1 / 2 : ℝ)],
            by push_cast; linarith⟩
          rw [Int.fract, hfl]
        change |raw (Int.fract s) - 0| < η
        rw [hfr, ← hraw_1]
        have hdist1 : dist (s - ((k - 1 : ℤ) : ℝ)) 1 < r₁ := by
          rw [Real.dist_eq, show s - ((k - 1 : ℤ) : ℝ) - 1 = s - (k : ℝ) by push_cast; ring]
          exact lt_of_lt_of_le hs (le_trans (min_le_left _ _) (min_le_right _ _))
        simpa [Real.dist_eq] using hr₁_spec hdist1
    · have hcont_fr : ContinuousAt Int.fract t := by
        have hlo : (⌊t⌋ : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) fun h => hint ⟨⌊t⌋, h.symm⟩
        have hhi : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
        have hloc : Int.fract =ᶠ[nhds t] fun s => s - (⌊t⌋ : ℝ) := by
          filter_upwards [Ioo_mem_nhds hlo hhi] with s hs
          have hfl : ⌊s⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr ⟨le_of_lt hs.1, hs.2⟩
          rw [Int.fract, hfl]
        exact ((continuous_id.sub continuous_const).continuousAt).congr hloc.symm
      exact (hraw_cont.continuousAt (x := Int.fract t)).comp hcont_fr
  refine ⟨hcont, hper, fun t => le_max_left _ _, fun t => ?_, ?_⟩
  · split_ifs with h
    · exact max_le (by norm_num) (min_le_left _ _)
    · change raw (Int.fract t) ≤ 0
      by_cases h1 : Int.fract t ≤ a
      · exact le_of_eq (hraw_zero_lo _ h1)
      · have h2 : b ≤ Int.fract t := by
          by_contra hlt; push Not at hlt h1; exact h ⟨le_of_lt h1, hlt⟩
        exact le_of_eq (hraw_zero_hi _ h2)
  · have hflat : ∀ u ∈ Set.Icc (a + δ) (b - δ), innerTrap a b δ u = 1 := fun u hu => by
      have hfr : Int.fract u = u := Int.fract_eq_self.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      unfold innerTrap; rw [hfr]
      have hmin : 1 ≤ min ((u - a) / δ) ((b - u) / δ) :=
        le_min ((one_le_div hδ).mpr (by linarith [hu.1])) ((one_le_div hδ).mpr (by linarith [hu.2]))
      rw [min_eq_left hmin, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (a + δ)) (hcont.intervalIntegrable (μ := volume) (a + δ) (b - δ))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (b - δ)) (hcont.intervalIntegrable (μ := volume) (b - δ) 1)
    have hnn1 : 0 ≤ ∫ u in (0 : ℝ)..(a + δ), innerTrap a b δ u :=
      intervalIntegral.integral_nonneg (by linarith) fun u _ => le_max_left _ _
    have hnn3 : 0 ≤ ∫ u in (b - δ)..1, innerTrap a b δ u :=
      intervalIntegral.integral_nonneg (by linarith) fun u _ => le_max_left _ _
    have hmid : ∫ u in (a + δ)..(b - δ), innerTrap a b δ u = (b - a) - 2 * δ := by
      have h1 : ∫ u in (a + δ)..(b - δ), innerTrap a b δ u = ∫ _u in (a + δ)..(b - δ), (1 : ℝ) :=
        intervalIntegral.integral_congr fun u hu => by
          rw [Set.uIcc_of_le (by linarith : a + δ ≤ b - δ)] at hu
          exact hflat u hu
      rw [h1, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
    linarith

/-- **Weyl's Equidistribution Criterion (1916)** (proved 100% from scratch):
    `x : ℕ → ℝ` is equidistributed modulo 1 iff every nonzero Weyl exponential average vanishes. -/
theorem weyl_equidistribution_criterion (x : ℕ → ℝ) :
    IsEquidistributed x ↔ ∀ h : ℤ, h ≠ 0 → Tendsto (weylSum x h) atTop (nhds 0) := by
  constructor
  · intro heq h hh
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (max (4 * Real.pi * |(h : ℝ)| / ε) (|(h : ℝ)| + 1))
    have hM_pos : 0 < M := by
      by_contra h0; push Not at h0
      have hM0 : M = 0 := Nat.eq_zero_of_le_zero h0
      subst hM0; simp at hM
      linarith [hM.2, abs_nonneg (h : ℝ)]
    have hM_gt_h : |(h : ℝ)| < (M : ℝ) := by
      linarith [lt_of_le_of_lt (le_max_right _ _) hM]
    have hstep_err : 2 * Real.pi * |(h : ℝ)| / (M : ℝ) < ε / 2 := by
      have h2 := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_left _ _) hM)
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]; linarith
    have hsub_tend : ∀ j : Fin M, Tendsto (fun N : ℕ =>
        (((Finset.range N).filter (fun n =>
          ((j.1 : ℝ) / (M : ℝ)) ≤ Int.fract (x n) ∧
          Int.fract (x n) < (((j.1 + 1 : ℕ) : ℝ) / (M : ℝ)))).card : ℝ) / (N : ℝ))
        atTop (nhds (1 / (M : ℝ))) := fun j => by
      have h := heq ((j.1 : ℝ) / (M : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (M : ℝ))
        (by positivity)
        (div_lt_div_of_pos_right (by push_cast; linarith) (Nat.cast_pos.mpr hM_pos))
        ((div_le_one (Nat.cast_pos.mpr hM_pos)).mpr (by exact_mod_cast j.2))
      have hlen : (((j.1 + 1 : ℕ) : ℝ) / (M : ℝ)) - ((j.1 : ℝ) / (M : ℝ)) = 1 / (M : ℝ) := by
        push_cast; field_simp [ne_of_gt (Nat.cast_pos.mpr hM_pos)]; ring
      rwa [hlen] at h
    have hgeom0 : ∑ j : Fin M, (((1 / (M : ℝ) : ℝ) : ℂ) * eChar ((h : ℝ) * ((j.1 : ℝ) / (M : ℝ)))) = 0 := by
      rw [← Finset.mul_sum]
      have hζ_ne1 : eChar ((h : ℝ) / (M : ℝ)) ≠ 1 := by
        intro h1; rw [eChar_eq_one_iff] at h1
        rcases h1 with ⟨k, hk⟩
        have hkeq : (h : ℝ) = (k : ℝ) * (M : ℝ) := (div_eq_iff (ne_of_gt (Nat.cast_pos.mpr hM_pos))).mp hk
        have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hkeq; exact hh (by exact_mod_cast hkeq)
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
          have habs : (k.natAbs : ℝ) = |(k : ℝ)| := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
          rw [← habs]; exact_mod_cast Int.natAbs_pos.mpr hk0
        have habs_h : |(h : ℝ)| = |(k : ℝ)| * (M : ℝ) := by
          rw [hkeq, abs_mul, abs_of_pos (show (0 : ℝ) < (M : ℝ) from Nat.cast_pos.mpr hM_pos)]
        nlinarith
      have hgen : ∀ k : ℕ, eChar ((h : ℝ) * ((k : ℝ) / (M : ℝ))) = (eChar ((h : ℝ) / (M : ℝ))) ^ k := fun k => by
        induction k with
        | zero => simp [eChar]
        | succ q ihq =>
          rw [show (h : ℝ) * (((q + 1 : ℕ) : ℝ) / (M : ℝ)) =
              (h : ℝ) * ((q : ℝ) / (M : ℝ)) + (h : ℝ) / (M : ℝ) by push_cast; ring,
              eChar_add, ihq, pow_succ]
      simp_rw [hgen]
      rw [Fin.sum_univ_eq_sum_range (fun j => (eChar ((h : ℝ) / (M : ℝ))) ^ j) M]
      have hMpow : (eChar ((h : ℝ) / (M : ℝ))) ^ M = 1 := by
        rw [← hgen M, div_self (ne_of_gt (Nat.cast_pos.mpr hM_pos)), mul_one, eChar_int]
      have hg := geom_sum_mul (eChar ((h : ℝ) / (M : ℝ))) M
      rw [hMpow, sub_self] at hg
      rw [(mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hζ_ne1), mul_zero]
    let stepAvg : ℕ → ℂ := fun N =>
      ∑ j : Fin M,
        ((((((Finset.range N).filter (fun n =>
          ((j.1 : ℝ) / (M : ℝ)) ≤ Int.fract (x n) ∧
          Int.fract (x n) < (((j.1 + 1 : ℕ) : ℝ) / (M : ℝ)))).card : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
        eChar ((h : ℝ) * ((j.1 : ℝ) / (M : ℝ)))
    have hstep_tend : Tendsto stepAvg atTop (nhds 0) := by
      rw [← hgeom0]
      exact tendsto_finset_sum' Finset.univ _ _ fun j _ =>
        ((Complex.continuous_ofReal.tendsto _).comp (hsub_tend j)).mul_const _
    rw [Metric.tendsto_atTop] at hstep_tend
    obtain ⟨N₀, hN₀⟩ := hstep_tend (ε / 2) (by positivity)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN))
    let bin : ℕ → Fin M := fun n =>
      ⟨Nat.floor ((M : ℝ) * Int.fract (x n)),
        (Nat.floor_lt (by positivity : 0 ≤ (M : ℝ) * Int.fract (x n))).mpr (by
          have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
          have hlt := Int.fract_lt_one (x n); nlinarith)⟩
    have hbin_iff : ∀ (n : ℕ) (j : Fin M),
        bin n = j ↔ ((j.1 : ℝ) / (M : ℝ)) ≤ Int.fract (x n) ∧
          Int.fract (x n) < (((j.1 + 1 : ℕ) : ℝ) / (M : ℝ)) := fun n j => by
      have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      rw [Fin.ext_iff, div_le_iff₀' hM_real, lt_div_iff₀' hM_real]
      dsimp only [bin]
      rw [Nat.floor_eq_iff (by positivity : 0 ≤ (M : ℝ) * Int.fract (x n))]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by push_cast at h2 ⊢; linarith⟩,
        fun ⟨h1, h2⟩ => ⟨by linarith, by push_cast at h2 ⊢; linarith⟩⟩
    have hstep_eq : stepAvg N =
        ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ n ∈ Finset.range N, eChar ((h : ℝ) * (((bin n).1 : ℝ) / (M : ℝ))) := by
      dsimp only [stepAvg]
      have hpart := (Finset.sum_fiberwise_of_maps_to (s := Finset.range N) (t := (Finset.univ : Finset (Fin M)))
        (g := bin) (fun _ _ => Finset.mem_univ _)
        (f := fun n => eChar ((h : ℝ) * (((bin n).1 : ℝ) / (M : ℝ))))).symm
      rw [hpart, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hfilt : (Finset.range N).filter (fun n => bin n = j) =
          (Finset.range N).filter (fun n =>
            ((j.1 : ℝ) / (M : ℝ)) ≤ Int.fract (x n) ∧
            Int.fract (x n) < (((j.1 + 1 : ℕ) : ℝ) / (M : ℝ))) :=
        Finset.filter_congr fun n _ => hbin_iff n j
      have hconst : ∑ n ∈ (Finset.range N).filter (fun n => bin n = j),
          eChar ((h : ℝ) * (((bin n).1 : ℝ) / (M : ℝ))) =
          (((Finset.range N).filter (fun n => bin n = j)).card : ℂ) *
            eChar ((h : ℝ) * ((j.1 : ℝ) / (M : ℝ))) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]
      rw [hconst, hfilt, ← mul_assoc]; congr 1; push_cast; ring
    have hclose : ‖weylSum x h N - stepAvg N‖ ≤ 2 * Real.pi * |(h : ℝ)| / (M : ℝ) := by
      rw [hstep_eq]; unfold weylSum
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      calc (1 / (N : ℝ)) * ‖∑ n ∈ Finset.range N,
            (eChar ((h : ℝ) * x n) - eChar ((h : ℝ) * (((bin n).1 : ℝ) / (M : ℝ))))‖
          ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
              ‖eChar ((h : ℝ) * x n) - eChar ((h : ℝ) * (((bin n).1 : ℝ) / (M : ℝ)))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (1 / (N : ℝ)) * ∑ _n ∈ Finset.range N, (2 * Real.pi * |(h : ℝ)| / (M : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
            have he : eChar ((h : ℝ) * x n) = eChar ((h : ℝ) * Int.fract (x n)) := by
              conv_lhs => rw [show x n = Int.fract (x n) + (⌊x n⌋ : ℝ) by rw [Int.fract]; ring, mul_add]
              rw [show (h : ℝ) * (⌊x n⌋ : ℝ) = ((h * ⌊x n⌋ : ℤ) : ℝ) by push_cast; ring, eChar_add_int]
            rw [he]
            have hbi := (hbin_iff n (bin n)).mp rfl
            have hdist_le : |Int.fract (x n) - ((bin n).1 : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
              rw [abs_of_nonneg (by linarith [hbi.1])]
              have hsub : (((bin n).1 + 1 : ℕ) : ℝ) / (M : ℝ) - ((bin n).1 : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
                push_cast; field_simp [ne_of_gt (Nat.cast_pos.mpr hM_pos)]; ring
              linarith [hbi.2]
            calc ‖eChar ((h : ℝ) * Int.fract (x n)) - eChar ((h : ℝ) * (((bin n).1 : ℝ) / (M : ℝ)))‖
                ≤ 2 * Real.pi * |(h : ℝ) * Int.fract (x n) - (h : ℝ) * (((bin n).1 : ℝ) / (M : ℝ))| :=
                  norm_eChar_sub_le _ _
              _ = 2 * Real.pi * (|(h : ℝ)| * |Int.fract (x n) - ((bin n).1 : ℝ) / (M : ℝ)|) := by
                  rw [← mul_sub, abs_mul]
              _ ≤ 2 * Real.pi * (|(h : ℝ)| * (1 / (M : ℝ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist_le (abs_nonneg _)) (by positivity)
              _ = 2 * Real.pi * |(h : ℝ)| / (M : ℝ) := by ring
        _ = 2 * Real.pi * |(h : ℝ)| / (M : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
                one_div_mul_cancel (ne_of_gt hN_pos), one_mul]
    have hst := hN₀ N (le_trans (le_max_left _ _) hN)
    rw [dist_zero_right] at hst ⊢
    calc ‖weylSum x h N‖ = ‖(weylSum x h N - stepAvg N) + stepAvg N‖ := by ring_nf
      _ ≤ ‖weylSum x h N - stepAvg N‖ + ‖stepAvg N‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  · intro hweyl a b ha hab hb
    rw [Metric.tendsto_atTop]
    intro ε hε
    let freq : ℕ → ℝ := fun N =>
      (((Finset.range N).filter (fun n => a ≤ Int.fract (x n) ∧ Int.fract (x n) < b)).card : ℝ) / (N : ℝ)
    let δLo : ℝ := min ((b - a) / 4) (ε / 4)
    have hLo := innerTrap_props ha hb (by positivity : 0 < δLo) (by linarith [min_le_left ((b - a) / 4) (ε / 4)])
    have hLo_tend := tendsto_avg_continuous_periodic_of_weyl hweyl hLo.1 hLo.2.1
    rw [Metric.tendsto_atTop] at hLo_tend
    obtain ⟨N₁, hN₁⟩ := hLo_tend (ε / 2) (by positivity)
    have hHi_ex : ∃ gHi : ℝ → ℝ, Continuous gHi ∧ (∀ t, gHi (t + 1) = gHi t) ∧
        (∀ t, (if a ≤ Int.fract t ∧ Int.fract t < b then (1 : ℝ) else 0) ≤ gHi t) ∧
        ∫ u in (0 : ℝ)..1, gHi u ≤ (b - a) + ε / 2 := by
      have hcomp_trap : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ 1 →
          ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, g (t + 1) = g t) ∧
            (∀ t, 0 ≤ g t) ∧
            (∀ t, g t ≤ if c ≤ Int.fract t ∧ Int.fract t < d then 1 else 0) ∧
            (d - c) - ε / 4 ≤ ∫ u in (0 : ℝ)..1, g u := by
        intro c d hc hcd hd
        by_cases heq : c = d
        · subst heq
          refine ⟨fun _ => 0, continuous_const, fun _ => rfl, fun _ => le_rfl, fun _ => by split_ifs <;> norm_num, ?_⟩
          simp; linarith
        · have hlt : c < d := lt_of_le_of_ne hcd heq
          let δc : ℝ := min ((d - c) / 4) (ε / 8)
          have hp := innerTrap_props hc hd (by positivity : 0 < δc) (by linarith [min_le_left ((d - c) / 4) (ε / 8)])
          exact ⟨innerTrap c d δc, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
            by linarith [hp.2.2.2.2, min_le_right ((d - c) / 4) (ε / 8)]⟩
      obtain ⟨g₁, hg1_c, hg1_p, hg1_nn, hg1_le, hg1_int⟩ := hcomp_trap 0 a le_rfl ha (by linarith)
      obtain ⟨g₂, hg2_c, hg2_p, hg2_nn, hg2_le, hg2_int⟩ := hcomp_trap b 1 (by linarith) hb le_rfl
      refine ⟨fun t => 1 - g₁ t - g₂ t, (continuous_const.sub hg1_c).sub hg2_c,
        fun t => by dsimp only; rw [hg1_p, hg2_p], fun t => ?_, ?_⟩
      · have h1 := hg1_le t; have h2 := hg2_le t
        split_ifs at h1 h2 ⊢ with h1c h2c h3c
        all_goals linarith [hg1_nn t, hg2_nn t]
      · dsimp only
        have hc1 : Continuous (fun u : ℝ => 1 - g₁ u) := continuous_const.sub hg1_c
        rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hg2_c.intervalIntegrable 0 1),
            intervalIntegral.integral_sub intervalIntegrable_const (hg1_c.intervalIntegrable 0 1),
            intervalIntegral.integral_const]
        simp only [sub_zero, smul_eq_mul, one_mul]; linarith
    obtain ⟨gHi, hgHi_c, hgHi_p, hgHi_ge, hgHi_int⟩ := hHi_ex
    have hHi_tend := tendsto_avg_continuous_periodic_of_weyl hweyl hgHi_c hgHi_p
    rw [Metric.tendsto_atTop] at hHi_tend
    obtain ⟨N₂, hN₂⟩ := hHi_tend (ε / 2) (by positivity)
    refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN))
    have hfreq_eq : freq N = (1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
        if a ≤ Int.fract (x n) ∧ Int.fract (x n) < b then (1 : ℝ) else 0 := by
      dsimp only [freq]; rw [Finset.sum_boole, div_eq_mul_inv, mul_comm, one_div]
    have hfreq_ge : (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, innerTrap a b δLo (x n) ≤ freq N := by
      rw [hfreq_eq]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hLo.2.2.2.1 (x n)) (by positivity)
    have hfreq_le : freq N ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, gHi (x n) := by
      rw [hfreq_eq]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hgHi_ge (x n)) (by positivity)
    have h1 := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
    have h2 := hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
    rw [Real.dist_eq] at h1 h2 ⊢
    have hδLo_le : δLo ≤ ε / 4 := min_le_right _ _
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h1).1, hLo.2.2.2.2],
      by linarith [(abs_lt.mp h2).2, hgHi_int]⟩

/-! ## Section 4: Weyl–Kronecker Irrational Rotation (1916) & Kronecker Density (1884) -/

/-- **Weyl–Kronecker Irrational Rotation Equidistribution (1916)**:
    For every irrational `α` and real shift `β`, `n ↦ n * α + β` is equidistributed modulo 1. -/
theorem weyl_irrational_rotation {α : ℝ} (hα : Irrational α) (β : ℝ) :
    IsEquidistributed (fun n : ℕ => (n : ℝ) * α + β) := by
  rw [weyl_equidistribution_criterion]
  intro h hh
  have hζ_ne1 : eChar ((h : ℝ) * α) ≠ 1 := by
    intro h1; rw [eChar_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have hq : (((k : ℚ) / (h : ℚ) : ℚ) : ℝ) = α := by
      have hhR : (h : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hh
      push_cast; field_simp [hhR]; linarith
    exact hα ⟨(k : ℚ) / (h : ℚ), hq⟩
  have hden_pos : 0 < ‖eChar ((h : ℝ) * α) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ_ne1)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (ε * ‖eChar ((h : ℝ) * α) - 1‖))
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN))
  rw [dist_zero_right]
  unfold weylSum
  have hsum_eq : ∑ n ∈ Finset.range N, eChar ((h : ℝ) * ((n : ℝ) * α + β)) =
      eChar ((h : ℝ) * β) * ∑ n ∈ Finset.range N, (eChar ((h : ℝ) * α)) ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hpow : ∀ k : ℕ, (eChar ((h : ℝ) * α)) ^ k = eChar ((h : ℝ) * ((k : ℝ) * α)) := fun k => by
      induction k with
      | zero => simp [eChar]
      | succ r ihr => rw [pow_succ, ihr, ← eChar_add]; congr 1; push_cast; ring
    rw [hpow n, ← eChar_add]; congr 1; ring
  have hgeom_le : ‖∑ n ∈ Finset.range N, (eChar ((h : ℝ) * α)) ^ n‖ ≤ 2 / ‖eChar ((h : ℝ) * α) - 1‖ := by
    rw [le_div_iff₀ hden_pos, ← norm_mul, geom_sum_mul]
    calc ‖(eChar ((h : ℝ) * α)) ^ N - 1‖
        ≤ ‖(eChar ((h : ℝ) * α)) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_eChar, one_pow, norm_one]; norm_num
  rw [hsum_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_eChar, one_mul]
  calc (1 / (N : ℝ)) * ‖∑ n ∈ Finset.range N, (eChar ((h : ℝ) * α)) ^ n‖
      ≤ (1 / (N : ℝ)) * (2 / ‖eChar ((h : ℝ) * α) - 1‖) :=
        mul_le_mul_of_nonneg_left hgeom_le (by positivity)
    _ < ε := by
        have hN_gt : 2 / (ε * ‖eChar ((h : ℝ) * α) - 1‖) < (N : ℝ) :=
          lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
        have h1 := (div_lt_iff₀ (by positivity)).mp hN_gt
        rw [one_div_mul_eq_div, div_lt_iff₀ hN_pos, div_lt_iff₀ hden_pos]; nlinarith

/-- **Kronecker's 1D Density Theorem (1884)**:
    For every irrational `α`, target `y ∈ [0, 1]`, `ε > 0`, and `N₀`, there exists `n ≥ N₀`
    with `|Int.fract (n * α) - y| < ε`. -/
theorem kronecker_density_irrational {α : ℝ} (hα : Irrational α)
    {y ε : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hε : 0 < ε) (N₀ : ℕ) :
    ∃ n ≥ N₀, |Int.fract ((n : ℝ) * α) - y| < ε := by
  let a : ℝ := max 0 (y - ε / 2)
  let b : ℝ := min 1 (y + ε / 2)
  have hab : a < b := by
    dsimp only [a, b]; rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have heq := weyl_irrational_rotation hα 0 a b (le_max_left _ _) hab (min_le_left _ _)
  simp only [add_zero] at heq
  rw [Metric.tendsto_atTop] at heq
  obtain ⟨N₁, hN₁⟩ := heq ((b - a) / 2) (by linarith)
  let N : ℕ := max N₁ (Nat.ceil (2 * ((N₀ : ℝ) + 1) / (b - a)) + 1)
  have hclose := hN₁ N (le_max_left _ _)
  rw [Real.dist_eq] at hclose
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (le_trans (Nat.le_add_left _ _) (le_max_right _ _))
  have hcard_gt : ((N₀ : ℝ)) <
      (((Finset.range N).filter (fun n : ℕ => a ≤ Int.fract ((n : ℝ) * α) ∧ Int.fract ((n : ℝ) * α) < b)).card : ℝ) := by
    have hlow : (b - a) / 2 <
        (((Finset.range N).filter (fun n : ℕ => a ≤ Int.fract ((n : ℝ) * α) ∧ Int.fract ((n : ℝ) * α) < b)).card : ℝ) / (N : ℝ) := by
      linarith [(abs_lt.mp hclose).1]
    have hmul := (lt_div_iff₀ hN_pos).mp hlow
    have hN_big : 2 * ((N₀ : ℝ) + 1) / (b - a) < (N : ℝ) := by
      have h1 : 2 * ((N₀ : ℝ) + 1) / (b - a) ≤ (Nat.ceil (2 * ((N₀ : ℝ) + 1) / (b - a)) : ℝ) := Nat.le_ceil _
      have h2_nat : Nat.ceil (2 * ((N₀ : ℝ) + 1) / (b - a)) + 1 ≤ N := le_max_right _ _
      have h2 : (Nat.ceil (2 * ((N₀ : ℝ) + 1) / (b - a)) : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast h2_nat
      linarith
    have h3 := (div_lt_iff₀ (sub_pos.mpr hab)).mp hN_big
    nlinarith
  have hcard_nat : N₀ < ((Finset.range N).filter (fun n : ℕ =>
      a ≤ Int.fract ((n : ℝ) * α) ∧ Int.fract ((n : ℝ) * α) < b)).card := by exact_mod_cast hcard_gt
  have hex : ∃ n ∈ (Finset.range N).filter (fun n : ℕ =>
      a ≤ Int.fract ((n : ℝ) * α) ∧ Int.fract ((n : ℝ) * α) < b), N₀ ≤ n := by
    by_contra hall; push Not at hall
    have hle := Finset.card_le_card (show _ ⊆ Finset.range N₀ from fun n hn => Finset.mem_range.mpr (hall n hn))
    rw [Finset.card_range] at hle; omega
  obtain ⟨n, hn_mem, hn_ge⟩ := hex
  have hfr := (Finset.mem_filter.mp hn_mem).2
  exact ⟨n, hn_ge, abs_lt.mpr ⟨by linarith [le_max_right 0 (y - ε / 2), hfr.1],
    by linarith [min_le_right 1 (y + ε / 2), hfr.2]⟩⟩

end FejerWeylCriterion
