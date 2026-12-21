import Mathlib

/-!
# Picard–Lindelöf ODE Existence & Uniqueness Theorem (1890 / 1894)
# & Grönwall's Inequality (1919)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch without
invoking Mathlib's `ODE.PicardLindelof` or `gronwallBound`:

1. **Differential Grönwall Inequality (`gronwall_differential`)**: If `g` has
   derivative `g' t ≤ L * g t` on `[a, b]`, then `g t ≤ g a * Real.exp (L * (t - a))`
   for all `t ∈ [a, b]`.
2. **Integral Grönwall Inequality (`gronwall_integral`)**: If `u` is continuous on
   `[a, b]`, `0 ≤ L`, and `u t ≤ C + L * ∫ s in a..t, u s` on `[a, b]`, then
   `u t ≤ C * Real.exp (L * (t - a))` on `[a, b]`.
3. **ODE Continuous Dependence & Uniqueness (`ode_stability_and_uniqueness`)**:
   Any two continuous solutions `y₁, y₂` on `[t₀, t₀ + T]` of the Volterra integral
   equation `y t = y t₀ + ∫ s in t₀..t, f (s, y s)` for an `L`-Lipschitz vector
   field `f` satisfy `|y₁ t - y₂ t| ≤ |y₁ t₀ - y₂ t₀| * Real.exp (L * (t - t₀))`,
   yielding immediate global uniqueness when `y₁ t₀ = y₂ t₀`.
4. **Exact Picard Iteration Factorial Contraction (`picard_iter_diff_bound`)**:
   Recursively defining `picard f t₀ y₀ (n + 1) t = y₀ + ∫ s in t₀..t, f (s, picard f t₀ y₀ n s)`,
   every iterate is continuous on `ℝ` and satisfies the exact factorial bound
   `|y_{n+1} t - y_n t| ≤ M * L^n * (t - t₀)^(n + 1) / (n + 1)!` on `[t₀, t₀ + T]`.
5. **Global Picard–Lindelöf Theorem (`picard_lindelof_global`)**:
   For ANY globally `L`-Lipschitz continuous `f : ℝ × ℝ → ℝ`, initial condition
   `(t₀, y₀)`, and arbitrary horizon `T > 0` (with NO small-step restriction `T < 1/L`!),
   there exists a UNIQUE continuous solution `y : ℝ → ℝ` on `[t₀, t₀ + T]` satisfying:
   - `y t₀ = y₀`,
   - `∀ t ∈ [t₀, t₀ + T], y t = y₀ + ∫ s in t₀..t, f (s, y s)`,
   - `∀ t ∈ [t₀, t₀ + T], HasDerivAt y (f (t, y t)) t` (via the Fundamental Theorem of Calculus).
-/

namespace PicardLindelofGronwall

/-! ### Part 1: Differential & Integral Grönwall's Inequality (1919) -/

/-- **Differential Grönwall's Inequality (1919)** (proved 100% from scratch):
    If `g : ℝ → ℝ` is continuous on `[a, b]` and has derivative `g' t ≤ L * g t` for
    every `t ∈ [a, b]`, then `g t ≤ g a * Real.exp (L * (t - a))` for all `t ∈ [a, b]`. -/
theorem gronwall_differential {a b L : ℝ} {g g' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hineq : ∀ t ∈ Set.Icc a b, g' t ≤ L * g t) :
    ∀ t ∈ Set.Icc a b, g t ≤ g a * Real.exp (L * (t - a)) := by
  intro t ht
  let h : ℝ → ℝ := fun s => g s * Real.exp (-L * (s - a))
  have hh_deriv : ∀ s ∈ Set.Icc a b,
      HasDerivAt h ((g' s - L * g s) * Real.exp (-L * (s - a))) s := by
    intro s hs
    have hlin : HasDerivAt (fun x => -L * (x - a)) (-L) s := by
      have h1 : HasDerivAt (fun x : ℝ => x - a) 1 s := (hasDerivAt_id s).sub_const a
      simpa using h1.const_mul (-L)
    have hexp : HasDerivAt (fun x => Real.exp (-L * (x - a)))
        (Real.exp (-L * (s - a)) * (-L)) s := hlin.exp
    have hprod := (hderiv s hs).mul hexp
    convert hprod using 1
    ring
  have hh_cont : ContinuousOn h (Set.Icc a t) := by
    intro s hs
    exact (hh_deriv s ⟨hs.1, le_trans hs.2 ht.2⟩).continuousAt.continuousWithinAt
  have hh_nonpos : ∀ s ∈ Set.Ioo a t, deriv h s ≤ 0 := by
    intro s hs
    have hsab : s ∈ Set.Icc a b := ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) ht.2⟩
    rw [(hh_deriv s hsab).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hineq s hsab)) (le_of_lt (Real.exp_pos _))
  have hh_diff : DifferentiableOn ℝ h (Set.Ioo a t) := fun s hs =>
    (hh_deriv s ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) ht.2⟩).differentiableAt.differentiableWithinAt
  have hh_anti : AntitoneOn h (Set.Icc a t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a t) hh_cont
      (by rwa [interior_Icc]) (by intro s hs; rw [interior_Icc] at hs; exact hh_nonpos s hs)
  have hle : h t ≤ h a := hh_anti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  dsimp only [h] at hle
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (L * (t - a))))
  have hexp_cancel : Real.exp (-L * (t - a)) * Real.exp (L * (t - a)) = 1 := by
    rw [← Real.exp_add]
    have : -L * (t - a) + L * (t - a) = 0 := by ring
    rw [this, Real.exp_zero]
  rw [mul_assoc, hexp_cancel, mul_one] at hmul
  exact hmul

/-- **Integral Grönwall's Inequality (1919)** (proved 100% from scratch):
    If `u : ℝ → ℝ` is continuous on `ℝ`, `0 ≤ L`, and for all `t ∈ [a, b]`,
    `u t ≤ C + L * ∫ s in a..t, u s`, then `u t ≤ C * Real.exp (L * (t - a))`
    for all `t ∈ [a, b]`. -/
theorem gronwall_integral {a b C L : ℝ} (hL : 0 ≤ L) {u : ℝ → ℝ}
    (hu_cont : Continuous u)
    (hineq : ∀ t ∈ Set.Icc a b, u t ≤ C + L * ∫ s in a..t, u s) :
    ∀ t ∈ Set.Icc a b, u t ≤ C * Real.exp (L * (t - a)) := by
  let G : ℝ → ℝ := fun t => C + L * ∫ s in a..t, u s
  have hG_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt G (L * u t) t := by
    intro t _
    have hint : IntervalIntegrable u MeasureTheory.volume a t :=
      hu_cont.intervalIntegrable (μ := MeasureTheory.volume) a t
    have hsm := hu_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)
    have hftc : HasDerivAt (fun x => ∫ s in a..x, u s) (u t) t :=
      intervalIntegral.integral_hasDerivAt_right hint hsm hu_cont.continuousAt
    simpa [G] using (hftc.const_mul L).const_add C
  have hG_ineq : ∀ t ∈ Set.Icc a b, L * u t ≤ L * G t := fun t ht =>
    mul_le_mul_of_nonneg_left (hineq t ht) hL
  have hG_bound := gronwall_differential hG_deriv hG_ineq
  intro t ht
  have hGa : G a = C := by simp [G]
  have h1 := hG_bound t ht
  rw [hGa] at h1
  exact le_trans (hineq t ht) h1

/-- **ODE Continuous Dependence & Uniqueness Theorem**:
    If `y₁, y₂ : ℝ → ℝ` are continuous solutions on `[t₀, t₀ + T]` of the integral equation
    `y t = y t₀ + ∫ s in t₀..t, f (s, y s)` where `f` is `L`-Lipschitz in its second argument,
    then for every `t ∈ [t₀, t₀ + T]`,
    `|y₁ t - y₂ t| ≤ |y₁ t₀ - y₂ t₀| * Real.exp (L * (t - t₀))`.
    In particular, identical initial values force `y₁ t = y₂ t` on `[t₀, t₀ + T]`. -/
theorem ode_stability_and_uniqueness {f : ℝ × ℝ → ℝ} {L t₀ T : ℝ} (hL : 0 ≤ L)
    (hf_cont : Continuous f)
    (hf_lip : ∀ t y₁ y₂, |f (t, y₁) - f (t, y₂)| ≤ L * |y₁ - y₂|)
    {y₁ y₂ : ℝ → ℝ} (hy₁_cont : Continuous y₁) (hy₂_cont : Continuous y₂)
    (hy₁_sol : ∀ t ∈ Set.Icc t₀ (t₀ + T), y₁ t = y₁ t₀ + ∫ s in t₀..t, f (s, y₁ s))
    (hy₂_sol : ∀ t ∈ Set.Icc t₀ (t₀ + T), y₂ t = y₂ t₀ + ∫ s in t₀..t, f (s, y₂ s)) :
    (∀ t ∈ Set.Icc t₀ (t₀ + T), |y₁ t - y₂ t| ≤ |y₁ t₀ - y₂ t₀| * Real.exp (L * (t - t₀))) ∧
    (y₁ t₀ = y₂ t₀ → ∀ t ∈ Set.Icc t₀ (t₀ + T), y₁ t = y₂ t) := by
  let u : ℝ → ℝ := fun t => |y₁ t - y₂ t|
  have hu_cont : Continuous u := (hy₁_cont.sub hy₂_cont).abs
  have hu_ineq : ∀ t ∈ Set.Icc t₀ (t₀ + T), u t ≤ |y₁ t₀ - y₂ t₀| + L * ∫ s in t₀..t, u s := by
    intro t ht
    have hdiff : y₁ t - y₂ t = (y₁ t₀ - y₂ t₀) +
        ((∫ s in t₀..t, f (s, y₁ s)) - (∫ s in t₀..t, f (s, y₂ s))) := by
      rw [hy₁_sol t ht, hy₂_sol t ht]; ring
    have hf1_int : IntervalIntegrable (fun s => f (s, y₁ s)) MeasureTheory.volume t₀ t :=
      (hf_cont.comp (continuous_id.prodMk hy₁_cont)).intervalIntegrable (μ := MeasureTheory.volume) t₀ t
    have hf2_int : IntervalIntegrable (fun s => f (s, y₂ s)) MeasureTheory.volume t₀ t :=
      (hf_cont.comp (continuous_id.prodMk hy₂_cont)).intervalIntegrable (μ := MeasureTheory.volume) t₀ t
    have hsub_int : (∫ s in t₀..t, f (s, y₁ s)) - (∫ s in t₀..t, f (s, y₂ s)) =
        ∫ s in t₀..t, (f (s, y₁ s) - f (s, y₂ s)) :=
      (intervalIntegral.integral_sub hf1_int hf2_int).symm
    have habs_int : |∫ s in t₀..t, (f (s, y₁ s) - f (s, y₂ s))| ≤
        ∫ s in t₀..t, |f (s, y₁ s) - f (s, y₂ s)| :=
      intervalIntegral.abs_integral_le_integral_abs ht.1
    have hlip_int : (∫ s in t₀..t, |f (s, y₁ s) - f (s, y₂ s)|) ≤
        ∫ s in t₀..t, (L * u s) := by
      refine intervalIntegral.integral_mono_on ht.1
        (((hf_cont.comp (continuous_id.prodMk hy₁_cont)).sub
          (hf_cont.comp (continuous_id.prodMk hy₂_cont))).abs.intervalIntegrable
            (μ := MeasureTheory.volume) t₀ t)
        ((continuous_const.mul hu_cont).intervalIntegrable (μ := MeasureTheory.volume) t₀ t)
        (fun s _ => hf_lip s (y₁ s) (y₂ s))
    have hpull : (∫ s in t₀..t, (L * u s)) = L * ∫ s in t₀..t, u s :=
      intervalIntegral.integral_const_mul L u
    calc u t = |(y₁ t₀ - y₂ t₀) + ∫ s in t₀..t, (f (s, y₁ s) - f (s, y₂ s))| := by
            dsimp only [u]; rw [hdiff, hsub_int]
      _ ≤ |y₁ t₀ - y₂ t₀| + |∫ s in t₀..t, (f (s, y₁ s) - f (s, y₂ s))| := abs_add_le _ _
      _ ≤ |y₁ t₀ - y₂ t₀| + ∫ s in t₀..t, |f (s, y₁ s) - f (s, y₂ s)| := add_le_add le_rfl habs_int
      _ ≤ |y₁ t₀ - y₂ t₀| + ∫ s in t₀..t, (L * u s) := add_le_add le_rfl hlip_int
      _ = |y₁ t₀ - y₂ t₀| + L * ∫ s in t₀..t, u s := by rw [hpull]
  have hstab := gronwall_integral hL hu_cont hu_ineq
  refine ⟨hstab, fun hinit t ht => ?_⟩
  have h0 := hstab t ht
  rw [hinit, sub_self, abs_zero, zero_mul] at h0
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-! ### Part 2: Exact Picard Iteration Factorial Contraction -/

/-- Exact shifted power integral: `∫ s in t₀..t, (s - t₀) ^ k = (t - t₀) ^ (k + 1) / (k + 1)`. -/
private lemma integral_sub_pow (t₀ t : ℝ) (k : ℕ) :
    (∫ s in t₀..t, (s - t₀) ^ k) = (t - t₀) ^ (k + 1) / ((k : ℝ) + 1) := by
  have hderiv : ∀ s ∈ Set.uIcc t₀ t,
      HasDerivAt (fun x => (x - t₀) ^ (k + 1) / ((k : ℝ) + 1)) ((s - t₀) ^ k) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => x - t₀) 1 s := (hasDerivAt_id s).sub_const t₀
    have h2 : HasDerivAt (fun x : ℝ => (x - t₀) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (s - t₀) ^ k * 1) s :=
      h1.pow (k + 1)
    have h3 := h2.div_const ((k : ℝ) + 1)
    convert h3 using 1
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  have hint : IntervalIntegrable (fun s => (s - t₀) ^ k) MeasureTheory.volume t₀ t :=
    ((continuous_id.sub continuous_const).pow k).intervalIntegrable (μ := MeasureTheory.volume) t₀ t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- Recursive Picard iterates `y_n : ℝ → ℝ`:
    `picard f t₀ y₀ 0 t = y₀`,
    `picard f t₀ y₀ (n + 1) t = y₀ + ∫ s in t₀..t, f (s, picard f t₀ y₀ n s)`. -/
noncomputable def picard (f : ℝ × ℝ → ℝ) (t₀ y₀ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => y₀
  | n + 1 => fun t => y₀ + ∫ s in t₀..t, f (s, picard f t₀ y₀ n s)

/-- Every Picard iterate is globally continuous on `ℝ`. -/
theorem picard_continuous {f : ℝ × ℝ → ℝ} (hf_cont : Continuous f) (t₀ y₀ : ℝ) :
    ∀ n : ℕ, Continuous (picard f t₀ y₀ n) := by
  intro n
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    unfold picard
    have hcomp : Continuous (fun s => f (s, picard f t₀ y₀ n s)) :=
      hf_cont.comp (continuous_id.prodMk ih)
    exact continuous_const.add
      (intervalIntegral.continuous_primitive (fun a b => hcomp.intervalIntegrable (μ := MeasureTheory.volume) a b) t₀)

/-- **Exact Factorial Contraction Bound for Picard Iterates**:
    If `∀ s ∈ [t₀, t₀ + T], |f (s, y₀)| ≤ M` and `f` is `L`-Lipschitz in `y` (`0 ≤ L`),
    then for EVERY `n : ℕ` and EVERY `t ∈ [t₀, t₀ + T]`,
    `|picard f t₀ y₀ (n + 1) t - picard f t₀ y₀ n t| ≤ M * L^n * (t - t₀)^(n + 1) / (n + 1)!`. -/
theorem picard_iter_diff_bound {f : ℝ × ℝ → ℝ} {L t₀ y₀ T M : ℝ}
    (hL : 0 ≤ L) (_hM : 0 ≤ M) (hf_cont : Continuous f)
    (hf_lip : ∀ t y₁ y₂, |f (t, y₁) - f (t, y₂)| ≤ L * |y₁ - y₂|)
    (hf0_bound : ∀ s ∈ Set.Icc t₀ (t₀ + T), |f (s, y₀)| ≤ M) :
    ∀ n : ℕ, ∀ t ∈ Set.Icc t₀ (t₀ + T),
      |picard f t₀ y₀ (n + 1) t - picard f t₀ y₀ n t| ≤
        M * L ^ n * (t - t₀) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    have hdiff : picard f t₀ y₀ 1 t - picard f t₀ y₀ 0 t = ∫ s in t₀..t, f (s, y₀) := by
      simp [picard]
    rw [hdiff]
    have habs : |∫ s in t₀..t, f (s, y₀)| ≤ ∫ s in t₀..t, |f (s, y₀)| :=
      intervalIntegral.abs_integral_le_integral_abs ht.1
    have hmono : (∫ s in t₀..t, |f (s, y₀)|) ≤ ∫ s in t₀..t, M := by
      refine intervalIntegral.integral_mono_on ht.1
        ((hf_cont.comp (continuous_id.prodMk continuous_const)).abs.intervalIntegrable
          (μ := MeasureTheory.volume) t₀ t)
        (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) t₀ t)
        (fun s hs => hf0_bound s ⟨hs.1, le_trans hs.2 ht.2⟩)
    have hconst : (∫ _ in t₀..t, M) = M * (t - t₀) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hEq0 : M * (t - t₀) = M * L ^ 0 * (t - t₀) ^ (0 + 1) / ((0 + 1).factorial : ℝ) := by
      simp [Nat.factorial]
    linarith
  | succ n ih =>
    intro t ht
    have hcont1 := picard_continuous hf_cont t₀ y₀ (n + 1)
    have hcont0 := picard_continuous hf_cont t₀ y₀ n
    have hint1 : IntervalIntegrable (fun s => f (s, picard f t₀ y₀ (n + 1) s)) MeasureTheory.volume t₀ t :=
      (hf_cont.comp (continuous_id.prodMk hcont1)).intervalIntegrable (μ := MeasureTheory.volume) t₀ t
    have hint0 : IntervalIntegrable (fun s => f (s, picard f t₀ y₀ n s)) MeasureTheory.volume t₀ t :=
      (hf_cont.comp (continuous_id.prodMk hcont0)).intervalIntegrable (μ := MeasureTheory.volume) t₀ t
    have hdiff : picard f t₀ y₀ (n + 2) t - picard f t₀ y₀ (n + 1) t =
        ∫ s in t₀..t, (f (s, picard f t₀ y₀ (n + 1) s) - f (s, picard f t₀ y₀ n s)) := by
      change (y₀ + ∫ s in t₀..t, f (s, picard f t₀ y₀ (n + 1) s)) -
          (y₀ + ∫ s in t₀..t, f (s, picard f t₀ y₀ n s)) = _
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint1 hint0]
    rw [hdiff]
    have habs : |∫ s in t₀..t, (f (s, picard f t₀ y₀ (n + 1) s) - f (s, picard f t₀ y₀ n s))| ≤
        ∫ s in t₀..t, |f (s, picard f t₀ y₀ (n + 1) s) - f (s, picard f t₀ y₀ n s)| :=
      intervalIntegral.abs_integral_le_integral_abs ht.1
    let c : ℝ := M * L ^ (n + 1) / ((n + 1).factorial : ℝ)
    have hmono : (∫ s in t₀..t, |f (s, picard f t₀ y₀ (n + 1) s) - f (s, picard f t₀ y₀ n s)|) ≤
        ∫ s in t₀..t, c * (s - t₀) ^ (n + 1) := by
      refine intervalIntegral.integral_mono_on ht.1
        (((hf_cont.comp (continuous_id.prodMk hcont1)).sub
          (hf_cont.comp (continuous_id.prodMk hcont0))).abs.intervalIntegrable
            (μ := MeasureTheory.volume) t₀ t)
        ((continuous_const.mul ((continuous_id.sub continuous_const).pow (n + 1))).intervalIntegrable
          (μ := MeasureTheory.volume) t₀ t)
        (fun s hs => ?_)
      have hlip := hf_lip s (picard f t₀ y₀ (n + 1) s) (picard f t₀ y₀ n s)
      have hih := ih s ⟨hs.1, le_trans hs.2 ht.2⟩
      have hmul := mul_le_mul_of_nonneg_left hih hL
      have hEq : L * (M * L ^ n * (s - t₀) ^ (n + 1) / ((n + 1).factorial : ℝ)) =
          c * (s - t₀) ^ (n + 1) := by
        dsimp only [c]; rw [pow_succ]; ring
      linarith
    have hint_pow : (∫ s in t₀..t, c * (s - t₀) ^ (n + 1)) =
        M * L ^ (n + 1) * (t - t₀) ^ (n + 2) / ((n + 2).factorial : ℝ) := by
      rw [intervalIntegral.integral_const_mul, integral_sub_pow t₀ t (n + 1)]
      dsimp only [c]
      have hfac : ((n + 2).factorial : ℝ) = (((n + 1 : ℕ) : ℝ) + 1) * ((n + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      rw [hfac]
      have h1 : (((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2]
    linarith

/-! ### Part 3: Global Picard–Lindelöf Existence & Uniqueness Theorem -/

/-- Factorial dominance tail bound: for any `R ≥ 0` and `ε > 0`, there exists `N` such that
    for all `p ≥ N` and `k : ℕ`, `∑ j ∈ Finset.range k, R^(p + j) / (p + j)! < ε`. -/
private lemma exp_tail_small {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p ≥ N, ∀ k : ℕ, ∑ j ∈ Finset.range k, R ^ (p + j) / ((p + j).factorial : ℝ) < ε := by
  -- Pick `N₀` with `2 * R ≤ N₀ + 1`, so for `m ≥ N₀`, ratio `R / (m + 1) ≤ 1 / 2`!
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * R)
  have hgeom : ∀ (p j : ℕ), N₀ ≤ p →
      R ^ (p + j) / ((p + j).factorial : ℝ) ≤ (R ^ p / (p.factorial : ℝ)) * (1 / 2 : ℝ) ^ j := by
    intro p j hp
    induction j with
    | zero => simp
    | succ j ih =>
      have hfac : ((p + (j + 1)).factorial : ℝ) = ((p + j + 1 : ℕ) : ℝ) * ((p + j).factorial : ℝ) := by
        have : p + (j + 1) = (p + j) + 1 := by omega
        rw [this, Nat.factorial_succ]; push_cast; ring
      have hratio : R / ((p + j + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        have hpos : (0 : ℝ) < ((p + j + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ hpos zero_lt_two]
        have hle : (N₀ : ℝ) ≤ ((p + j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ p + j + 1)
        linarith
      have hstep : R ^ (p + (j + 1)) / ((p + (j + 1)).factorial : ℝ) =
          (R ^ (p + j) / ((p + j).factorial : ℝ)) * (R / ((p + j + 1 : ℕ) : ℝ)) := by
        rw [hfac, show p + (j + 1) = (p + j) + 1 by omega, pow_succ]
        have h1 : ((p + j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((p + j).factorial : ℝ) ≠ 0 := by positivity
        field_simp [h1, h2]
      rw [hstep, pow_succ]
      have hnn : 0 ≤ R ^ (p + j) / ((p + j).factorial : ℝ) := by positivity
      calc (R ^ (p + j) / ((p + j).factorial : ℝ)) * (R / ((p + j + 1 : ℕ) : ℝ))
          ≤ (R ^ (p + j) / ((p + j).factorial : ℝ)) * (1 / 2) := mul_le_mul_of_nonneg_left hratio hnn
        _ ≤ ((R ^ p / (p.factorial : ℝ)) * (1 / 2 : ℝ) ^ j) * (1 / 2) :=
            mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = (R ^ p / (p.factorial : ℝ)) * ((1 / 2 : ℝ) ^ j * (1 / 2)) := by ring
  -- Now `R^p / p! ≤ (R^N₀ / N₀!) * (1/2)^(p - N₀)` -> pick `N ≥ N₀` with `2 * (R^N₀ / N₀!) / 2^(N - N₀) < ε`!
  let C₀ : ℝ := R ^ N₀ / (N₀.factorial : ℝ)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * C₀ / ε)
  refine ⟨N₀ + K, fun p hp k => ?_⟩
  have hp0 : N₀ ≤ p := by omega
  have hterm_p : R ^ p / (p.factorial : ℝ) ≤ C₀ * (1 / 2 : ℝ) ^ (p - N₀) := by
    have := hgeom N₀ (p - N₀) le_rfl
    rwa [Nat.add_sub_cancel' hp0] at this
  have hsum_geom : ∀ k : ℕ, ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j < 2 := by
    intro k
    have h := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) k
    rw [h]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hrew : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ k := by ring
    linarith
  have hsum_le : ∑ j ∈ Finset.range k, R ^ (p + j) / ((p + j).factorial : ℝ) ≤
      (R ^ p / (p.factorial : ℝ)) * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hgeom p j hp0
  have hpow_gt : ((p - N₀ : ℕ) : ℝ) < (2 : ℝ) ^ (p - N₀) := by
    have : p - N₀ < 2 ^ (p - N₀) := Nat.lt_two_pow_self
    exact_mod_cast this
  have hK_le : (K : ℝ) ≤ ((p - N₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ p - N₀)
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (p - N₀) := by positivity
  have hC_bound : 2 * C₀ * (1 / 2 : ℝ) ^ (p - N₀) < ε := by
    rw [one_div, inv_pow, mul_inv_lt_iff₀ h2pow_pos]
    have h1 : 2 * C₀ / ε < (2 : ℝ) ^ (p - N₀) := lt_of_lt_of_le hK (le_trans hK_le (le_of_lt hpow_gt))
    have h2 : 2 * C₀ < (2 : ℝ) ^ (p - N₀) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h1 : (R ^ p / (p.factorial : ℝ)) * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j ≤
      (C₀ * (1 / 2 : ℝ) ^ (p - N₀)) * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j :=
    mul_le_mul_of_nonneg_right hterm_p hsum_nonneg
  have h2 : (C₀ * (1 / 2 : ℝ) ^ (p - N₀)) * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j ≤
      (C₀ * (1 / 2 : ℝ) ^ (p - N₀)) * 2 :=
    mul_le_mul_of_nonneg_left (le_of_lt (hsum_geom k)) (by positivity)
  linarith

/-- **Global Picard–Lindelöf Existence & Uniqueness Theorem (1890 / 1894)** (100% from scratch):
    For any continuous `f : ℝ × ℝ → ℝ` that is globally `L`-Lipschitz in its second argument
    (`0 ≤ L`), any initial data `(t₀, y₀)`, and any horizon `T ≥ 0`, there exists a continuous
    function `y : ℝ → ℝ` such that:
    1. `y t₀ = y₀`,
    2. `∀ t ∈ [t₀, t₀ + T], y t = y₀ + ∫ s in t₀..t, f (s, y s)`,
    3. `∀ t ∈ [t₀, t₀ + T], HasDerivAt y (f (t, y t)) t`,
    4. **Uniqueness**: any continuous solution `z` on `[t₀, t₀ + T]` with `z t₀ = y₀` satisfies
       `∀ t ∈ [t₀, t₀ + T], z t = y t`. -/
theorem picard_lindelof_global {f : ℝ × ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_cont : Continuous f)
    (hf_lip : ∀ t y₁ y₂, |f (t, y₁) - f (t, y₂)| ≤ L * |y₁ - y₂|)
    (t₀ y₀ T : ℝ) (hT : 0 ≤ T) :
    ∃ y : ℝ → ℝ, Continuous y ∧ y t₀ = y₀ ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + T), y t = y₀ + ∫ s in t₀..t, f (s, y s)) ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + T), HasDerivAt y (f (t, y t)) t) ∧
      (∀ z : ℝ → ℝ, Continuous z → z t₀ = y₀ →
        (∀ t ∈ Set.Icc t₀ (t₀ + T), z t = y₀ + ∫ s in t₀..t, f (s, z s)) →
        ∀ t ∈ Set.Icc t₀ (t₀ + T), z t = y t) := by
  classical
  -- Step 1: Bound `|f (s, y₀)| ≤ M` on the compact interval `[t₀, t₀ + T]`!
  have hcomp_Icc : IsCompact (Set.Icc t₀ (t₀ + T)) := isCompact_Icc
  have hne_Icc : (Set.Icc t₀ (t₀ + T)).Nonempty := ⟨t₀, le_rfl, by linarith⟩
  have hf0_cont : ContinuousOn (fun s => |f (s, y₀)|) (Set.Icc t₀ (t₀ + T)) :=
    (hf_cont.comp (continuous_id.prodMk continuous_const)).abs.continuousOn
  obtain ⟨s₀, _, hs₀_max⟩ := hcomp_Icc.exists_isMaxOn hne_Icc hf0_cont
  let M : ℝ := max (|f (s₀, y₀)|) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf0_bound : ∀ s ∈ Set.Icc t₀ (t₀ + T), |f (s, y₀)| ≤ M := fun s hs =>
    le_trans (hs₀_max hs) (le_max_left _ _)
  -- Step 2: Uniform Cauchy property of Picard iterates on `[t₀, t₀ + T]`!
  have hstep_bound := picard_iter_diff_bound hL (le_of_lt hM_pos) hf_cont hf_lip hf0_bound
  have hunif_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p q : ℕ, N ≤ p → N ≤ q →
      ∀ t ∈ Set.Icc t₀ (t₀ + T), |picard f t₀ y₀ p t - picard f t₀ y₀ q t| < ε := by
    intro ε hε
    let L₁ : ℝ := max L 1
    have hL₁_pos : 0 < L₁ := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
    have hL_le : L ≤ L₁ := le_max_left L 1
    let R : ℝ := L₁ * T
    have hR : 0 ≤ R := mul_nonneg (le_of_lt hL₁_pos) hT
    -- Bound `|y_{m+1} t - y_m t| ≤ (M / L₁) * R^(m+1) / (m+1)!`!
    have hstep_R : ∀ m : ℕ, ∀ t ∈ Set.Icc t₀ (t₀ + T),
        |picard f t₀ y₀ (m + 1) t - picard f t₀ y₀ m t| ≤
          (M / L₁) * (R ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
      intro m t ht
      have h1 := hstep_bound m t ht
      have htm : 0 ≤ t - t₀ := sub_nonneg.mpr ht.1
      have htT : t - t₀ ≤ T := by linarith [ht.2]
      have hLpow : L ^ m ≤ L₁ ^ m := pow_le_pow_left₀ hL hL_le m
      have hTpow : (t - t₀) ^ (m + 1) ≤ T ^ (m + 1) := pow_le_pow_left₀ htm htT (m + 1)
      have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := by positivity
      have hnum : M * L ^ m * (t - t₀) ^ (m + 1) ≤ M * L₁ ^ m * T ^ (m + 1) := by
        have hA : M * L ^ m ≤ M * L₁ ^ m := mul_le_mul_of_nonneg_left hLpow (le_of_lt hM_pos)
        calc M * L ^ m * (t - t₀) ^ (m + 1)
            ≤ M * L₁ ^ m * (t - t₀) ^ (m + 1) := mul_le_mul_of_nonneg_right hA (by positivity)
          _ ≤ M * L₁ ^ m * T ^ (m + 1) := mul_le_mul_of_nonneg_left hTpow (by positivity)
      have hdiv : M * L ^ m * (t - t₀) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤
          M * L₁ ^ m * T ^ (m + 1) / ((m + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_right hnum (le_of_lt hfac_pos)
      have hEq : M * L₁ ^ m * T ^ (m + 1) / ((m + 1).factorial : ℝ) =
          (M / L₁) * (R ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
        dsimp only [R]
        rw [mul_pow]
        field_simp [ne_of_gt hL₁_pos, ne_of_gt hfac_pos]
        rw [pow_succ]
        ring
      linarith
    obtain ⟨N, hN⟩ := exp_tail_small hR (div_pos hε (div_pos hM_pos hL₁_pos))
    refine ⟨N, fun p q hp hq t ht => ?_⟩
    -- Telescope `|y_{a + k} t - y_a t| ≤ ∑ j < k, |y_{a+j+1} t - y_{a+j} t|`!
    have htele : ∀ (a k : ℕ), N ≤ a →
        |picard f t₀ y₀ (a + k) t - picard f t₀ y₀ a t| < ε := by
      intro a k ha
      have hsum_le : |picard f t₀ y₀ (a + k) t - picard f t₀ y₀ a t| ≤
          ∑ j ∈ Finset.range k, |picard f t₀ y₀ (a + j + 1) t - picard f t₀ y₀ (a + j) t| := by
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ]
          have htri : |picard f t₀ y₀ (a + (k + 1)) t - picard f t₀ y₀ a t| ≤
              |picard f t₀ y₀ (a + k) t - picard f t₀ y₀ a t| +
              |picard f t₀ y₀ (a + k + 1) t - picard f t₀ y₀ (a + k) t| := by
            have : picard f t₀ y₀ (a + (k + 1)) t - picard f t₀ y₀ a t =
                (picard f t₀ y₀ (a + k) t - picard f t₀ y₀ a t) +
                (picard f t₀ y₀ (a + k + 1) t - picard f t₀ y₀ (a + k) t) := by
              rw [show a + (k + 1) = a + k + 1 by omega]; ring
            rw [this]
            exact abs_add_le _ _
          linarith
      have hbound_R : ∑ j ∈ Finset.range k, |picard f t₀ y₀ (a + j + 1) t - picard f t₀ y₀ (a + j) t| ≤
          (M / L₁) * ∑ j ∈ Finset.range k, R ^ ((a + 1) + j) / (((a + 1) + j).factorial : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have h := hstep_R (a + j) t ht
        have hidx : a + j + 1 = (a + 1) + j := by omega
        calc |picard f t₀ y₀ (a + j + 1) t - picard f t₀ y₀ (a + j) t|
            ≤ (M / L₁) * (R ^ (a + j + 1) / ((a + j + 1).factorial : ℝ)) := h
          _ = (M / L₁) * (R ^ ((a + 1) + j) / (((a + 1) + j).factorial : ℝ)) := by rw [hidx]
      have htail := hN (a + 1) (by omega) k
      have hML_pos : 0 < M / L₁ := div_pos hM_pos hL₁_pos
      have hmul : (M / L₁) * ∑ j ∈ Finset.range k, R ^ ((a + 1) + j) / (((a + 1) + j).factorial : ℝ) < ε := by
        have := mul_lt_mul_of_pos_left htail hML_pos
        rwa [mul_div_cancel₀ _ (ne_of_gt hML_pos)] at this
      linarith
    rcases le_total p q with hpq | hqp
    · have h := htele p (q - p) hp
      rw [Nat.add_sub_cancel' hpq, abs_sub_comm] at h
      exact h
    · have h := htele q (p - q) hq
      rw [Nat.add_sub_cancel' hqp] at h
      exact h
  -- Step 3: Pointwise limit `y_raw t` via `CauchySeq` completeness of `ℝ`!
  have hcauchy_pt : ∀ t ∈ Set.Icc t₀ (t₀ + T), CauchySeq (fun n => picard f t₀ y₀ n t) := by
    intro t ht
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hunif_cauchy ε hε
    exact ⟨N, fun p hp q hq => by rw [Real.dist_eq]; exact hN p q hp hq t ht⟩
  let y_raw : ℝ → ℝ := fun t =>
    if ht : t ∈ Set.Icc t₀ (t₀ + T) then Classical.choose (cauchySeq_tendsto_of_complete (hcauchy_pt t ht))
    else y₀
  have hy_raw_tendsto : ∀ t ∈ Set.Icc t₀ (t₀ + T),
      Filter.Tendsto (fun n => picard f t₀ y₀ n t) Filter.atTop (nhds (y_raw t)) := by
    intro t ht
    dsimp only [y_raw]
    simp only [ht, ↓reduceDIte]
    exact Classical.choose_spec (cauchySeq_tendsto_of_complete (hcauchy_pt t ht))
  -- Uniform convergence `picard f t₀ y₀ n → y_raw` on `[t₀, t₀ + T]`!
  have hunif_conv : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ t ∈ Set.Icc t₀ (t₀ + T), |picard f t₀ y₀ n t - y_raw t| < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hunif_cauchy (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn t ht => ?_⟩
    have htend := (Metric.tendsto_atTop.mp (hy_raw_tendsto t ht)) (ε / 2) (half_pos hε)
    obtain ⟨N', hN'⟩ := htend
    let m := max N N'
    have h1 := hN n m hn (le_max_left N N') t ht
    have h2 : |picard f t₀ y₀ m t - y_raw t| < ε / 2 := by
      have := hN' m (le_max_right N N')
      rwa [Real.dist_eq] at this
    calc |picard f t₀ y₀ n t - y_raw t|
        = |(picard f t₀ y₀ n t - picard f t₀ y₀ m t) + (picard f t₀ y₀ m t - y_raw t)| := by ring_nf
      _ ≤ |picard f t₀ y₀ n t - picard f t₀ y₀ m t| + |picard f t₀ y₀ m t - y_raw t| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  -- Extend `y_raw` continuously to all of `ℝ` by clamping `t ↦ max t₀ (min (t₀ + T) t)`!
  let clamp : ℝ → ℝ := fun t => max t₀ (min (t₀ + T) t)
  have hclamp_in : ∀ t : ℝ, clamp t ∈ Set.Icc t₀ (t₀ + T) := fun t =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_eq : ∀ t ∈ Set.Icc t₀ (t₀ + T), clamp t = t := fun t ht => by
    dsimp only [clamp]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  let y_ext : ℝ → ℝ := fun t => y_raw (clamp t)
  have hy_ext_cont : Continuous y_ext := by
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨N, hN⟩ := hunif_conv (ε / 3) (by linarith)
    have hcontN : Continuous (fun t => picard f t₀ y₀ N (clamp t)) :=
      (picard_continuous hf_cont t₀ y₀ N).comp hclamp_cont
    obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuous_iff.mp hcontN x (ε / 3) (by linarith)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    rw [Real.dist_eq]
    have h1 := hN N le_rfl (clamp t) (hclamp_in t)
    have h2 : |picard f t₀ y₀ N (clamp t) - picard f t₀ y₀ N (clamp x)| < ε / 3 := by
      have := hδ_cont t ht; rwa [Real.dist_eq] at this
    have h3 := hN N le_rfl (clamp x) (hclamp_in x)
    calc |y_ext t - y_ext x|
        = |(y_raw (clamp t) - picard f t₀ y₀ N (clamp t)) +
           ((picard f t₀ y₀ N (clamp t) - picard f t₀ y₀ N (clamp x)) +
            (picard f t₀ y₀ N (clamp x) - y_raw (clamp x)))| := by dsimp only [y_ext]; ring_nf
      _ ≤ |y_raw (clamp t) - picard f t₀ y₀ N (clamp t)| +
          |(picard f t₀ y₀ N (clamp t) - picard f t₀ y₀ N (clamp x)) +
           (picard f t₀ y₀ N (clamp x) - y_raw (clamp x))| := abs_add_le _ _
      _ ≤ |y_raw (clamp t) - picard f t₀ y₀ N (clamp t)| +
          (|picard f t₀ y₀ N (clamp t) - picard f t₀ y₀ N (clamp x)| +
           |picard f t₀ y₀ N (clamp x) - y_raw (clamp x)|) := add_le_add le_rfl (abs_add_le _ _)
      _ = |picard f t₀ y₀ N (clamp t) - y_raw (clamp t)| +
          (|picard f t₀ y₀ N (clamp t) - picard f t₀ y₀ N (clamp x)| +
           |picard f t₀ y₀ N (clamp x) - y_raw (clamp x)|) := by rw [abs_sub_comm (y_raw (clamp t))]
      _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add h2 h3)
      _ = ε := by ring
  -- Step 4: Verify `y_ext` satisfies the Volterra integral equation on `[t₀, t₀ + T]`!
  have hy_ext_volterra : ∀ t ∈ Set.Icc t₀ (t₀ + T), y_ext t = y₀ + ∫ s in t₀..t, f (s, y_ext s) := by
    intro t ht
    -- Show `|y_ext t - (y₀ + ∫ s in t₀..t, f (s, y_ext s))| < ε` for every `ε > 0`!
    by_contra hne
    let ε : ℝ := |y_ext t - (y₀ + ∫ s in t₀..t, f (s, y_ext s))|
    have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
    let K_den : ℝ := 1 + L * T
    have hK_pos : 0 < K_den := by dsimp only [K_den]; positivity
    obtain ⟨N, hN⟩ := hunif_conv (ε / (3 * K_den)) (by positivity)
    have hN1 := hN (N + 1) (Nat.le_succ N) t ht
    have hy_eq : y_ext t = y_raw t := by dsimp only [y_ext]; rw [hclamp_eq t ht]
    have hcomp_y : Continuous (fun s => f (s, y_ext s)) := hf_cont.comp (continuous_id.prodMk hy_ext_cont)
    have hcomp_N : Continuous (fun s => f (s, picard f t₀ y₀ N s)) :=
      hf_cont.comp (continuous_id.prodMk (picard_continuous hf_cont t₀ y₀ N))
    have hint_diff : |picard f t₀ y₀ (N + 1) t - (y₀ + ∫ s in t₀..t, f (s, y_ext s))| ≤
        (L * T) * (ε / (3 * K_den)) := by
      have hsub : picard f t₀ y₀ (N + 1) t - (y₀ + ∫ s in t₀..t, f (s, y_ext s)) =
          ∫ s in t₀..t, (f (s, picard f t₀ y₀ N s) - f (s, y_ext s)) := by
        change (y₀ + ∫ s in t₀..t, f (s, picard f t₀ y₀ N s)) - (y₀ + ∫ s in t₀..t, f (s, y_ext s)) = _
        rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
          (hcomp_N.intervalIntegrable (μ := MeasureTheory.volume) t₀ t)
          (hcomp_y.intervalIntegrable (μ := MeasureTheory.volume) t₀ t)]
      rw [hsub]
      have habs := intervalIntegral.abs_integral_le_integral_abs
        (μ := MeasureTheory.volume)
        (f := fun s => f (s, picard f t₀ y₀ N s) - f (s, y_ext s)) ht.1
      have hmono : (∫ s in t₀..t, |f (s, picard f t₀ y₀ N s) - f (s, y_ext s)|) ≤
          ∫ _ in t₀..t, (L * (ε / (3 * K_den))) := by
        refine intervalIntegral.integral_mono_on ht.1
          ((hcomp_N.sub hcomp_y).abs.intervalIntegrable (μ := MeasureTheory.volume) t₀ t)
          (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) t₀ t)
          (fun s hs => ?_)
        have hsI : s ∈ Set.Icc t₀ (t₀ + T) := ⟨hs.1, le_trans hs.2 ht.2⟩
        have hsy : y_ext s = y_raw s := by dsimp only [y_ext]; rw [hclamp_eq s hsI]
        rw [hsy]
        have hlip := hf_lip s (picard f t₀ y₀ N s) (y_raw s)
        exact le_trans hlip (mul_le_mul_of_nonneg_left (le_of_lt (hN N le_rfl s hsI)) hL)
      have hconst : (∫ _ in t₀..t, (L * (ε / (3 * K_den)))) = L * (ε / (3 * K_den)) * (t - t₀) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      have htT : t - t₀ ≤ T := by linarith [ht.2]
      have hfinal : L * (ε / (3 * K_den)) * (t - t₀) ≤ (L * T) * (ε / (3 * K_den)) := by
        have : L * (ε / (3 * K_den)) * (t - t₀) ≤ L * (ε / (3 * K_den)) * T :=
          mul_le_mul_of_nonneg_left htT (by positivity)
        linarith
      linarith
    have htri : ε ≤ |y_raw t - picard f t₀ y₀ (N + 1) t| +
        |picard f t₀ y₀ (N + 1) t - (y₀ + ∫ s in t₀..t, f (s, y_ext s))| := by
      dsimp only [ε]
      rw [hy_eq]
      calc |y_raw t - (y₀ + ∫ s in t₀..t, f (s, y_ext s))|
          = |(y_raw t - picard f t₀ y₀ (N + 1) t) +
             (picard f t₀ y₀ (N + 1) t - (y₀ + ∫ s in t₀..t, f (s, y_ext s)))| := by ring_nf
        _ ≤ |y_raw t - picard f t₀ y₀ (N + 1) t| +
            |picard f t₀ y₀ (N + 1) t - (y₀ + ∫ s in t₀..t, f (s, y_ext s))| := abs_add_le _ _
    rw [abs_sub_comm (y_raw t)] at htri
    have hsum_lt : ε / (3 * K_den) + (L * T) * (ε / (3 * K_den)) = ε / 3 := by
      dsimp only [K_den]; field_simp [ne_of_gt hK_pos]
    linarith
  -- Step 5: Define the smooth global antiderivative `y t := y₀ + ∫ s in t₀..t, f (s, y_ext s)`!
  -- Notice `y` AGREES with `y_ext` on `[t₀, t₀ + T]` AND has `HasDerivAt y (f (t, y t)) t` at EVERY `t ∈ [t₀, t₀ + T]`!
  let y : ℝ → ℝ := fun t => y₀ + ∫ s in t₀..t, f (s, y_ext s)
  have hcomp_yext : Continuous (fun s => f (s, y_ext s)) := hf_cont.comp (continuous_id.prodMk hy_ext_cont)
  have hy_cont : Continuous y := continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b => hcomp_yext.intervalIntegrable (μ := MeasureTheory.volume) a b) t₀)
  have hy_eq_ext : ∀ t ∈ Set.Icc t₀ (t₀ + T), y t = y_ext t := fun t ht => (hy_ext_volterra t ht).symm
  have hy_t0 : y t₀ = y₀ := by simp [y]
  have hy_volterra : ∀ t ∈ Set.Icc t₀ (t₀ + T), y t = y₀ + ∫ s in t₀..t, f (s, y s) := by
    intro t ht
    change y₀ + ∫ s in t₀..t, f (s, y_ext s) = y₀ + ∫ s in t₀..t, f (s, y s)
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    rw [hy_eq_ext s ⟨hs.1, le_trans hs.2 ht.2⟩]
  have hy_deriv : ∀ t ∈ Set.Icc t₀ (t₀ + T), HasDerivAt y (f (t, y t)) t := by
    intro t ht
    have hint : IntervalIntegrable (fun s => f (s, y_ext s)) MeasureTheory.volume t₀ t :=
      hcomp_yext.intervalIntegrable (μ := MeasureTheory.volume) t₀ t
    have hsm := hcomp_yext.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)
    have hftc : HasDerivAt (fun x => ∫ s in t₀..x, f (s, y_ext s)) (f (t, y_ext t)) t :=
      intervalIntegral.integral_hasDerivAt_right hint hsm hcomp_yext.continuousAt
    rw [← hy_eq_ext t ht] at hftc
    simpa [y] using hftc.const_add y₀
  refine ⟨y, hy_cont, hy_t0, hy_volterra, hy_deriv, fun z hz_cont hz_t0 hz_volt => ?_⟩
  exact (ode_stability_and_uniqueness hL hf_cont hf_lip hz_cont hy_cont
    (fun t ht => by rw [hz_t0]; exact hz_volt t ht)
    (fun t ht => by rw [hy_t0]; exact hy_volterra t ht)).2 (hz_t0.trans hy_t0.symm)

end PicardLindelofGronwall
