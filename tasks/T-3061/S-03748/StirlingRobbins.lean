import Mathlib

/-!
# Stirling's Approximation Formula (1730) & Robbins' Sharp Bounds (1955)

A 100%-from-scratch formalization in Lean 4 + Mathlib (without invoking Mathlib's
`Stirling` or `Wallis` theorems), establishing:

1. **Calculus Log-Ratio Bounds**:
   For all `t ∈ (0, 1)`,
   `2 t + (2/3) t^3 < log ((1 + t) / (1 - t)) < 2 t + 2 t^3 / (3 (1 - t^2))`,
   proved via elementary derivatives (`strictMonoOn_of_deriv_pos`).
2. **Robbins' Telescoping Step Bounds (1955)**:
   Setting `stirlingLog n = log (n!) - (n + 1/2) log n + n`, for every `n ≥ 1`:
   `1/(12 n + 1) - 1/(12(n+1) + 1) < stirlingLog n - stirlingLog (n+1) < 1/(12 n) - 1/(12(n+1))`.
3. **Convergence & Strict Monotone Enclosure**:
   `stirlingLog n` converges to a finite constant `C`, with strict two-sided bounds
   `1 / (12 n + 1) < stirlingLog n - C < 1 / (12 n)` for all `n ≥ 1`.
4. **Wallis Sine-Power Integrals & Wallis's Product Formula (1656)**:
   From `W_k = ∫₀^(π/2) (sin x)^k dx`, proving `W_{k+2} = ((k+1)/(k+2)) W_k` via the
   Fundamental Theorem of Calculus, closed forms for `W_{2n}` and `W_{2n+1}`, and
   `((4^n (n!)^2)^2) / (((2n)!)^2 * n) → π`.
5. **Exact Identification of Stirling's Constant**:
   `exp C = √(2 π)` and `C = log (√(2 π))`.
6. **Robbins' Sharp Double-Sided Factorial Theorem (1955)**:
   For every `n ≥ 1`,
   `√(2 π n) (n / e)^n exp(1 / (12 n + 1)) < n! < √(2 π n) (n / e)^n exp(1 / (12 n))`.
7. **Stirling's Asymptotic Formula (1730) & Central Binomial Asymptotics**:
   `n! / (√(2 π n) (n / e)^n) → 1`, sharp two-sided bounds on `C(2n, n)` (including
   `C(2n, n) < 4^n / √(π n)`), and `C(2n, n) / (4^n / √(π n)) → 1`.
-/

namespace StirlingRobbins

open Real Finset Filter Topology
open scoped BigOperators

/-! ## Section 1: Elementary Calculus Bounds on `log ((1 + t) / (1 - t))` -/

/-- For all `t ∈ (0, 1)`, `2 t + (2 / 3) t^3 < log ((1 + t) / (1 - t))`. -/
theorem log_ratio_lower_bound {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    2 * t + (2 / 3) * t ^ 3 < Real.log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun s => Real.log (1 + s) - Real.log (1 - s) - 2 * s - (2 / 3) * s ^ 3
  have hg_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      HasDerivAt g (2 * s ^ 4 / (1 - s ^ 2)) s := by
    intro s hs
    have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
    have hs2 : 1 - s ≠ 0 := by linarith [hs.2, ht1]
    have h1 : HasDerivAt (fun x => Real.log (1 + x)) ((1 + s)⁻¹ * 1) s :=
      (Real.hasDerivAt_log hs1).comp s ((hasDerivAt_id s).const_add 1)
    have h2 : HasDerivAt (fun x => Real.log (1 - x)) ((1 - s)⁻¹ * (0 - 1)) s :=
      (Real.hasDerivAt_log hs2).comp s ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
    have h3 : HasDerivAt (fun x => 2 * x) (2 * 1) s := (hasDerivAt_id s).const_mul 2
    have h4 : HasDerivAt (fun x => (2 / 3 : ℝ) * x ^ 3) ((2 / 3 : ℝ) * (3 * s ^ 2)) s := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 3) ((3 : ℕ) * s ^ (3 - 1)) s := hasDerivAt_pow 3 s
      simpa using hp.const_mul (2 / 3 : ℝ)
    have hcomb := ((h1.sub h2).sub h3).sub h4
    convert hcomb using 1
    have h1s2 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2, ht1]
    field_simp [hs1, hs2, h1s2]
    ring
  have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
    refine (((ContinuousOn.log (continuousOn_const.add continuousOn_id) ?_).sub
      (ContinuousOn.log (continuousOn_const.sub continuousOn_id) ?_)).sub
      (continuousOn_const.mul continuousOn_id)).sub
      (continuousOn_const.mul (continuousOn_pow 3))
    · intro s hs; change 1 + s ≠ 0; exact ne_of_gt (by linarith [hs.1])
    · intro s hs; change 1 - s ≠ 0; exact ne_of_gt (by linarith [hs.2, ht1])
  have hg_mono : StrictMonoOn g (Set.Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hg_cont ?_
    intro s hs
    rw [interior_Icc] at hs
    rw [(hg_deriv s hs).deriv]
    have hs0 : 0 < s := hs.1
    have hnum : 0 < 2 * s ^ 4 := by positivity
    have hden : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2, ht1]
    exact div_pos hnum hden
  have h0lt : g 0 < g t := hg_mono ⟨le_rfl, le_of_lt ht0⟩ ⟨le_of_lt ht0, le_rfl⟩ ht0
  have hg0 : g 0 = 0 := by simp [g]
  have hdiv : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) :=
    Real.log_div (by linarith) (by linarith)
  rw [hdiv]
  dsimp only [g] at h0lt
  linarith

/-- For all `t ∈ (0, 1)`, `log ((1 + t) / (1 - t)) < 2 t + 2 t^3 / (3 (1 - t^2))`. -/
theorem log_ratio_upper_bound {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) < 2 * t + 2 * t ^ 3 / (3 * (1 - t ^ 2)) := by
  let h : ℝ → ℝ := fun s =>
    2 * s + 2 * s ^ 3 / (3 * (1 - s ^ 2)) - (Real.log (1 + s) - Real.log (1 - s))
  have hh_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      HasDerivAt h (4 * s ^ 4 / (3 * (1 - s ^ 2) ^ 2)) s := by
    intro s hs
    have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
    have hs2 : 1 - s ≠ 0 := by linarith [hs.2, ht1]
    have h1s2 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2, ht1]
    have h3s2 : 3 * (1 - s ^ 2) ≠ 0 := mul_ne_zero (by norm_num) h1s2
    have h1 : HasDerivAt (fun x => 2 * x) (2 * 1) s := (hasDerivAt_id s).const_mul 2
    have hnum : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (2 * (3 * s ^ 2)) s := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 3) ((3 : ℕ) * s ^ (3 - 1)) s := hasDerivAt_pow 3 s
      simpa using hp.const_mul (2 : ℝ)
    have hden : HasDerivAt (fun x : ℝ => 3 * (1 - x ^ 2)) (3 * (0 - 2 * s)) s := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) ((2 : ℕ) * s ^ (2 - 1)) s := hasDerivAt_pow 2 s
      have hsub : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (0 - 2 * s) s := by
        convert (hasDerivAt_const s (1 : ℝ)).sub hp using 1
        norm_num
      exact hsub.const_mul 3
    have hq := hnum.div hden h3s2
    have hl1 : HasDerivAt (fun x => Real.log (1 + x)) ((1 + s)⁻¹ * 1) s :=
      (Real.hasDerivAt_log hs1).comp s ((hasDerivAt_id s).const_add 1)
    have hl2 : HasDerivAt (fun x => Real.log (1 - x)) ((1 - s)⁻¹ * (0 - 1)) s :=
      (Real.hasDerivAt_log hs2).comp s ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
    have hcomb := (h1.add hq).sub (hl1.sub hl2)
    convert hcomb using 1
    field_simp [hs1, hs2, h1s2, h3s2]
    ring
  have hh_cont : ContinuousOn h (Set.Icc 0 t) := by
    refine ((continuousOn_const.mul continuousOn_id).add
      ((continuousOn_const.mul (continuousOn_pow 3)).div
        (continuousOn_const.mul (continuousOn_const.sub (continuousOn_pow 2))) ?_)).sub
      ((ContinuousOn.log (continuousOn_const.add continuousOn_id) ?_).sub
        (ContinuousOn.log (continuousOn_const.sub continuousOn_id) ?_))
    · intro s hs
      change 3 * (1 - s ^ 2) ≠ 0
      have hpos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2, ht1]
      exact ne_of_gt (by positivity)
    · intro s hs; change 1 + s ≠ 0; exact ne_of_gt (by linarith [hs.1])
    · intro s hs; change 1 - s ≠ 0; exact ne_of_gt (by linarith [hs.2, ht1])
  have hh_mono : StrictMonoOn h (Set.Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hh_cont ?_
    intro s hs
    rw [interior_Icc] at hs
    rw [(hh_deriv s hs).deriv]
    have hs0 : 0 < s := hs.1
    have hnum : 0 < 4 * s ^ 4 := by positivity
    have hden : 0 < 3 * (1 - s ^ 2) ^ 2 := by
      have : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2, ht1]
      positivity
    exact div_pos hnum hden
  have h0lt : h 0 < h t := hh_mono ⟨le_rfl, le_of_lt ht0⟩ ⟨le_of_lt ht0, le_rfl⟩ ht0
  have hh0 : h 0 = 0 := by simp [h]
  have hdiv : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) :=
    Real.log_div (by linarith) (by linarith)
  rw [hdiv]
  dsimp only [h] at h0lt
  linarith

/-! ## Section 2: Robbins' Telescoping Step Bounds and Monotone Convergence -/

/-- The logarithmic Stirling sequence `a_n = log(n!) - (n + 1/2) log n + n`. -/
noncomputable def stirlingLog (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) - ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) + (n : ℝ)

/-- Exact consecutive difference of `stirlingLog`:
    `stirlingLog n - stirlingLog (n + 1) = (n + 1/2) * log ((n + 1) / n) - 1`. -/
lemma stirlingLog_diff {n : ℕ} (hn : 1 ≤ n) :
    stirlingLog n - stirlingLog (n + 1) =
      ((n : ℝ) + 1 / 2) * Real.log (((n : ℝ) + 1) / (n : ℝ)) - 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfac_succ : (((n + 1).factorial : ℕ) : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hlog_fac : Real.log (((n + 1).factorial : ℕ) : ℝ) =
      Real.log ((n : ℝ) + 1) + Real.log (n.factorial : ℝ) := by
    rw [hfac_succ, Real.log_mul (by linarith) (ne_of_gt hfac_pos)]
  have hlog_div : Real.log (((n : ℝ) + 1) / (n : ℝ)) = Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) :=
    Real.log_div (by linarith) (ne_of_gt hn_pos)
  unfold stirlingLog
  rw [hlog_fac, hlog_div]
  push_cast
  ring

/-- **Robbins' Sharp Step Inequality (1955)**:
    For every `n ≥ 1`,
    `1/(12n+1) - 1/(12(n+1)+1) < stirlingLog n - stirlingLog (n+1) < 1/(12n) - 1/(12(n+1))`. -/
theorem robbins_step_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * (n : ℝ) + 1) - 1 / (12 * ((n + 1 : ℕ) : ℝ) + 1) <
      stirlingLog n - stirlingLog (n + 1) ∧
    stirlingLog n - stirlingLog (n + 1) <
      1 / (12 * (n : ℝ)) - 1 / (12 * ((n + 1 : ℕ) : ℝ)) := by
  rw [stirlingLog_diff hn]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  let x : ℝ := 1 / (2 * (n : ℝ) + 1)
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by
    dsimp only [x]
    rw [div_lt_one (by linarith)]
    linarith
  have hratio : ((n : ℝ) + 1) / (n : ℝ) = (1 + x) / (1 - x) := by
    dsimp only [x]
    have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by linarith
    have h1mx : 1 - 1 / (2 * (n : ℝ) + 1) ≠ 0 := by
      have : 1 / (2 * (n : ℝ) + 1) < 1 := hx1
      linarith
    field_simp [h2n1, h1mx]
    ring
  have hhalf : (n : ℝ) + 1 / 2 = 1 / (2 * x) := by
    dsimp only [x]
    have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by linarith
    field_simp [h2n1]
  rw [hratio, hhalf]
  have hlo := log_ratio_lower_bound hx0 hx1
  have hup := log_ratio_upper_bound hx0 hx1
  have h2x_pos : 0 < 2 * x := by positivity
  have hstep_lo : x ^ 2 / 3 < 1 / (2 * x) * Real.log ((1 + x) / (1 - x)) - 1 := by
    have hmul : 1 / (2 * x) * (2 * x + (2 / 3) * x ^ 3) <
        1 / (2 * x) * Real.log ((1 + x) / (1 - x)) :=
      mul_lt_mul_of_pos_left hlo (by positivity)
    have hsimp : 1 / (2 * x) * (2 * x + (2 / 3) * x ^ 3) - 1 = x ^ 2 / 3 := by
      field_simp [ne_of_gt hx0]
      ring
    linarith
  have hstep_up : 1 / (2 * x) * Real.log ((1 + x) / (1 - x)) - 1 < x ^ 2 / (3 * (1 - x ^ 2)) := by
    have hmul : 1 / (2 * x) * Real.log ((1 + x) / (1 - x)) <
        1 / (2 * x) * (2 * x + 2 * x ^ 3 / (3 * (1 - x ^ 2))) :=
      mul_lt_mul_of_pos_left hup (by positivity)
    have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx0, hx1]
    have hsimp : 1 / (2 * x) * (2 * x + 2 * x ^ 3 / (3 * (1 - x ^ 2))) - 1 =
        x ^ 2 / (3 * (1 - x ^ 2)) := by
      field_simp [ne_of_gt hx0, h1mx2]
      ring
    linarith
  constructor
  · -- Compare 1/(12n+1) - 1/(12(n+1)+1) < x^2 / 3 = 1 / (3 (2n+1)^2)
    have hcmp : 1 / (12 * (n : ℝ) + 1) - 1 / (12 * ((n + 1 : ℕ) : ℝ) + 1) < x ^ 2 / 3 := by
      dsimp only [x]
      push_cast
      have hd1 : (0 : ℝ) < 12 * (n : ℝ) + 1 := by linarith
      have hd2 : (0 : ℝ) < 12 * ((n : ℝ) + 1) + 1 := by linarith
      have hd3 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by linarith
      rw [div_sub_div _ _ (ne_of_gt hd1) (ne_of_gt hd2)]
      have hpow : (1 / (2 * (n : ℝ) + 1)) ^ 2 / 3 = 1 / (3 * (2 * (n : ℝ) + 1) ^ 2) := by
        field_simp [ne_of_gt hd3]
      rw [hpow, div_lt_div_iff₀ (mul_pos hd1 hd2) (by positivity)]
      nlinarith
    exact lt_trans hcmp hstep_lo
  · -- Exact identity x^2 / (3 (1 - x^2)) = 1/(12n) - 1/(12(n+1))
    have heq : x ^ 2 / (3 * (1 - x ^ 2)) =
        1 / (12 * (n : ℝ)) - 1 / (12 * ((n + 1 : ℕ) : ℝ)) := by
      dsimp only [x]
      push_cast
      have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by linarith
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      have hn1 : (n : ℝ) + 1 ≠ 0 := by linarith
      have h1mx2_eq : 1 - (1 / (2 * (n : ℝ) + 1)) ^ 2 =
          4 * (n : ℝ) * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) ^ 2 := by
        field_simp [h2n1]; ring
      rw [h1mx2_eq]
      field_simp [h2n1, hn0, hn1]
      ring
    linarith

/-- Convergence of `stirlingLog` with strict two-sided Robbins error bounds for all `n ≥ 1`. -/
theorem stirlingLog_converges :
    ∃ C : ℝ, Tendsto stirlingLog atTop (nhds C) ∧
      ∀ n : ℕ, 1 ≤ n →
        1 / (12 * (n : ℝ) + 1) < stirlingLog n - C ∧
        stirlingLog n - C < 1 / (12 * (n : ℝ)) := by
  let a : ℕ → ℝ := fun k => stirlingLog (k + 1)
  let u : ℕ → ℝ := fun k => a k - 1 / (12 * ((k + 1 : ℕ) : ℝ))
  let v : ℕ → ℝ := fun k => a k - 1 / (12 * ((k + 1 : ℕ) : ℝ) + 1)
  have hu_strict : StrictMono u := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have hstep := (robbins_step_bounds (n := k + 1) (by omega)).2
    dsimp only [u, a]
    linarith
  have hv_strict : StrictAnti v := by
    refine strictAnti_nat_of_succ_lt fun k => ?_
    have hstep := (robbins_step_bounds (n := k + 1) (by omega)).1
    dsimp only [v, a]
    linarith
  have ha_anti : Antitone a := by
    refine antitone_nat_of_succ_le fun k => ?_
    have hstep := (robbins_step_bounds (n := k + 1) (by omega)).1
    have hd1 : (0 : ℝ) < 12 * ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    have hd2 : (0 : ℝ) < 12 * ((k + 2 : ℕ) : ℝ) + 1 := by positivity
    have hpos : 0 < 1 / (12 * ((k + 1 : ℕ) : ℝ) + 1) - 1 / (12 * ((k + 2 : ℕ) : ℝ) + 1) := by
      rw [sub_pos, one_div_lt_one_div hd2 hd1]
      push_cast; linarith
    dsimp only [a]
    linarith
  have ha_bdd : BddBelow (Set.range a) := by
    refine ⟨u 0, ?_⟩
    rintro y ⟨k, rfl⟩
    have h1 : u 0 ≤ a k - 1 / (12 * ((k + 1 : ℕ) : ℝ)) := hu_strict.monotone (Nat.zero_le k)
    have hpos : (0 : ℝ) < 1 / (12 * ((k + 1 : ℕ) : ℝ)) := by positivity
    linarith
  let C : ℝ := ⨅ k, a k
  have ha_lim : Tendsto a atTop (nhds C) := tendsto_atTop_ciInf ha_anti ha_bdd
  have hmain_lim : Tendsto stirlingLog atTop (nhds C) :=
    (tendsto_add_atTop_iff_nat 1).mp ha_lim
  have hinv_zero : Tendsto (fun k : ℕ => 1 / (12 * ((k + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ => 12 * ((k + 1 : ℕ) : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))
    exact (tendsto_inv_atTop_zero.comp h1).congr fun k => (one_div _).symm
  have hinv1_zero : Tendsto (fun k : ℕ => 1 / (12 * ((k + 1 : ℕ) : ℝ) + 1)) atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ => 12 * ((k + 1 : ℕ) : ℝ) + 1) atTop atTop :=
      (Filter.Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))).atTop_add tendsto_const_nhds
    exact (tendsto_inv_atTop_zero.comp h1).congr fun k => (one_div _).symm
  have hu_lim : Tendsto u atTop (nhds C) := by
    simpa only [sub_zero] using ha_lim.sub hinv_zero
  have hv_lim : Tendsto v atTop (nhds C) := by
    simpa only [sub_zero] using ha_lim.sub hinv1_zero
  refine ⟨C, hmain_lim, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hu_lt : u k < C := by
    have hle : u (k + 1) ≤ C :=
      ge_of_tendsto hu_lim (eventually_atTop.mpr ⟨k + 1, fun m hm => hu_strict.monotone hm⟩)
    exact lt_of_lt_of_le (hu_strict (Nat.lt_succ_self k)) hle
  have hv_gt : C < v k := by
    have hge : C ≤ v (k + 1) :=
      le_of_tendsto hv_lim (eventually_atTop.mpr ⟨k + 1, fun m hm => hv_strict.antitone hm⟩)
    exact lt_of_le_of_lt hge (hv_strict (Nat.lt_succ_self k))
  dsimp only [u, v, a] at hu_lt hv_gt
  constructor <;> linarith

/-! ## Section 3: Wallis Sine-Power Integrals and Wallis's Product (1656) -/

/-- The `k`-th Wallis sine-power integral `W_k = ∫₀^(π/2) (sin x)^k dx`. -/
noncomputable def wallisIntegral (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..(Real.pi / 2), (Real.sin x) ^ k

lemma wallisIntegral_zero : wallisIntegral 0 = Real.pi / 2 := by
  simp [wallisIntegral]

lemma wallisIntegral_one : wallisIntegral 1 = 1 := by
  simp [wallisIntegral]

/-- **Wallis Recurrence**: `W_{k+2} = ((k + 1) / (k + 2)) * W_k` for every `k : ℕ`. -/
theorem wallisIntegral_recurrence (k : ℕ) :
    wallisIntegral (k + 2) = ((k + 1 : ℝ) / (k + 2 : ℝ)) * wallisIntegral k := by
  let F : ℝ → ℝ := fun x => -((Real.sin x) ^ (k + 1) * Real.cos x)
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F ((k + 2 : ℝ) * (Real.sin x) ^ (k + 2) - (k + 1 : ℝ) * (Real.sin x) ^ k) x := by
    intro x _
    have hs : HasDerivAt (fun t => (Real.sin t) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (Real.sin x) ^ k * Real.cos x) x := by
      simpa only [Function.comp_def, Nat.add_sub_cancel] using
        (hasDerivAt_pow (k + 1) (Real.sin x)).comp x (Real.hasDerivAt_sin x)
    have hc : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
    have hprod := (hs.mul hc).neg
    convert hprod using 1
    have hpyth : (Real.cos x) ^ 2 = 1 - (Real.sin x) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq x]
    have h1 : (Real.sin x) ^ (k + 2) = (Real.sin x) ^ k * (Real.sin x) ^ 2 := by ring
    have h2 : (Real.sin x) ^ (k + 1) * (-Real.sin x) = -((Real.sin x) ^ (k + 2)) := by ring
    have h3 : (((k + 1 : ℕ) : ℝ) * (Real.sin x) ^ k * Real.cos x) * Real.cos x =
        (((k + 1 : ℕ) : ℝ) * (Real.sin x) ^ k) * (Real.cos x) ^ 2 := by ring
    rw [h3, h2, hpyth, h1]
    push_cast
    ring
  have hint_k : IntervalIntegrable (fun x => (Real.sin x) ^ k) MeasureTheory.volume 0 (Real.pi / 2) :=
    (Real.continuous_sin.pow k).intervalIntegrable 0 (Real.pi / 2)
  have hint_k2 : IntervalIntegrable (fun x => (Real.sin x) ^ (k + 2)) MeasureTheory.volume 0 (Real.pi / 2) :=
    (Real.continuous_sin.pow (k + 2)).intervalIntegrable 0 (Real.pi / 2)
  have hftc : (∫ x in (0 : ℝ)..(Real.pi / 2),
      ((k + 2 : ℝ) * (Real.sin x) ^ (k + 2) - (k + 1 : ℝ) * (Real.sin x) ^ k)) =
      F (Real.pi / 2) - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((hint_k2.const_mul (k + 2 : ℝ)).sub (hint_k.const_mul (k + 1 : ℝ)))
  have hF0 : F (Real.pi / 2) - F 0 = 0 := by
    simp [F, Real.cos_pi_div_two, Real.sin_zero]
  rw [hF0, intervalIntegral.integral_sub (hint_k2.const_mul _) (hint_k.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  change (k + 2 : ℝ) * wallisIntegral (k + 2) - (k + 1 : ℝ) * wallisIntegral k = 0 at hftc
  have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
  field_simp [hk2]
  linarith

/-- Closed form of the even Wallis integral `W_{2n}`. -/
theorem wallisIntegral_even (n : ℕ) :
    wallisIntegral (2 * n) =
      (((2 * n).factorial : ℝ) / ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2)) * (Real.pi / 2) := by
  induction n with
  | zero => simp [wallisIntegral_zero]
  | succ m ih =>
    have hrec : wallisIntegral (2 * (m + 1)) =
        ((2 * m + 1 : ℝ) / (2 * m + 2 : ℝ)) * wallisIntegral (2 * m) := by
      have h := wallisIntegral_recurrence (2 * m)
      have heq : 2 * (m + 1) = 2 * m + 2 := by ring
      rw [heq, h]
      push_cast; ring
    rw [hrec, ih]
    have hfac1 : ((2 * (m + 1)).factorial : ℝ) =
        (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ) := by
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac2 : (((m + 1).factorial : ℕ) : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac1, hfac2, pow_succ]
    have h1 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    have h2 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4]
    ring

/-- Closed form of the odd Wallis integral `W_{2n+1}`. -/
theorem wallisIntegral_odd (n : ℕ) :
    wallisIntegral (2 * n + 1) =
      ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2) / (((2 * n + 1).factorial : ℝ)) := by
  induction n with
  | zero => simp [wallisIntegral_one]
  | succ m ih =>
    have hrec : wallisIntegral (2 * (m + 1) + 1) =
        ((2 * m + 2 : ℝ) / (2 * m + 3 : ℝ)) * wallisIntegral (2 * m + 1) := by
      have h := wallisIntegral_recurrence (2 * m + 1)
      have heq : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
      rw [heq, h]
      push_cast; ring
    rw [hrec, ih]
    have hfac1 : ((2 * (m + 1) + 1).factorial : ℝ) =
        (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 2) * ((2 * m + 1).factorial : ℝ) := by
      have h1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by ring
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac2 : (((m + 1).factorial : ℕ) : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac1, hfac2, pow_succ]
    have h1 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
    have h2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((2 * m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h1, h2, h3]
    ring

lemma wallisIntegral_antitone (k : ℕ) : wallisIntegral (k + 1) ≤ wallisIntegral k := by
  refine intervalIntegral.integral_mono_on (by positivity)
    ((Real.continuous_sin.pow (k + 1)).intervalIntegrable 0 (Real.pi / 2))
    ((Real.continuous_sin.pow k).intervalIntegrable 0 (Real.pi / 2)) ?_
  intro x hx
  have hs0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have hs1 : Real.sin x ≤ 1 := Real.sin_le_one x
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg hs0 k) hs1

lemma wallisIntegral_even_pos (n : ℕ) : 0 < wallisIntegral (2 * n) := by
  rw [wallisIntegral_even]
  have h1 : (0 : ℝ) < ((2 * n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpi : 0 < Real.pi / 2 := by positivity
  positivity

/-- **Wallis's Product Limit (1656)**:
    `((4^n * (n!)^2)^2) / (((2n)!)^2 * n) → π` as `n → ∞`. -/
theorem wallis_product_tendsto :
    Tendsto (fun n : ℕ =>
      ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2) ^ 2 / (((2 * n).factorial : ℝ) ^ 2 * (n : ℝ)))
      atTop (nhds Real.pi) := by
  have hratio_lim :
      Tendsto (fun n : ℕ => wallisIntegral (2 * n + 1) / wallisIntegral (2 * n)) atTop (nhds 1) := by
    have hlo : Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) atTop (nhds 1) := by
      have hrewrite : (fun n : ℕ => (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) =
          fun n : ℕ => 1 - 1 / (2 * (n : ℝ) + 2) := by
        ext n
        have hd : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hd]; ring
      rw [hrewrite]
      have hz : Tendsto (fun n : ℕ => 1 / (2 * (n : ℝ) + 2)) atTop (nhds 0) := by
        have hinf : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 2) atTop atTop :=
          (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop).atTop_add
            tendsto_const_nhds
        exact (tendsto_inv_atTop_zero.comp hinf).congr fun n => (one_div _).symm
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hz
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds ?_ ?_
    · intro n
      have hpos : 0 < wallisIntegral (2 * n) := wallisIntegral_even_pos n
      have h1 : wallisIntegral (2 * n + 2) ≤ wallisIntegral (2 * n + 1) :=
        wallisIntegral_antitone (2 * n + 1)
      have hrec : wallisIntegral (2 * n + 2) =
          ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) * wallisIntegral (2 * n) := by
        simpa [Nat.cast_mul, Nat.cast_add] using wallisIntegral_recurrence (2 * n)
      rw [le_div_iff₀ hpos]
      linarith
    · intro n
      have hpos : 0 < wallisIntegral (2 * n) := wallisIntegral_even_pos n
      rw [div_le_one hpos]
      exact wallisIntegral_antitone (2 * n)
  have hfactor_lim :
      Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) / (2 * (n : ℝ))) atTop (nhds 1) := by
    have hz : Tendsto (fun n : ℕ => 1 / (2 * (n : ℝ))) atTop (nhds 0) := by
      have hinf : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
      exact (tendsto_inv_atTop_zero.comp hinf).congr fun n => (one_div _).symm
    have hlim : Tendsto (fun n : ℕ => 1 + 1 / (2 * (n : ℝ))) atTop (nhds 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hz
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  have hprod_lim :
      Tendsto (fun n : ℕ =>
        (wallisIntegral (2 * n + 1) / wallisIntegral (2 * n)) *
        ((2 * (n : ℝ) + 1) / (2 * (n : ℝ))) * Real.pi) atTop (nhds Real.pi) := by
    simpa using ((hratio_lim.mul hfactor_lim).mul_const Real.pi)
  refine hprod_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [wallisIntegral_odd, wallisIntegral_even]
  have hfac2n1 : ((2 * n + 1).factorial : ℝ) = (2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac2n1]
  have h1 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h3 : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h5 : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [h1, h2, h3, h4, h5, hpi]

/-! ## Section 4: Exact Identification of Stirling's Constant `C = log √(2π)` -/

/-- Exact exponential evaluation of `stirlingLog n` for `n ≥ 1`. -/
lemma exp_stirlingLog_eq {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (stirlingLog n) =
      (n.factorial : ℝ) / ((n : ℝ) ^ n * Real.exp (-(n : ℝ)) * Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  unfold stirlingLog
  rw [Real.exp_add, Real.exp_sub, Real.exp_log hfac_pos, add_mul, Real.exp_add]
  have hpow : Real.exp ((n : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ n := by
    rw [mul_comm, ← Real.rpow_def_of_pos hn_pos, Real.rpow_natCast]
  have hsqrt : Real.exp ((1 / 2 : ℝ) * Real.log (n : ℝ)) = Real.sqrt (n : ℝ) := by
    rw [mul_comm, ← Real.rpow_def_of_pos hn_pos, Real.sqrt_eq_rpow]
  rw [hpow, hsqrt]
  have h1 : (n : ℝ) ^ n ≠ 0 := by positivity
  have h2 : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
  have h3 : Real.exp (-(n : ℝ)) ≠ 0 := ne_of_gt (Real.exp_pos _)
  rw [Real.exp_neg]
  field_simp [h1, h2, h3]

/-- **Exact Limit of `stirlingLog`**: `stirlingLog n → log √(2π)` as `n → ∞`,
    with strict Robbins bounds `1/(12n+1) < stirlingLog n - log √(2π) < 1/(12n)` for all `n ≥ 1`. -/
theorem stirlingLog_tendsto_log_sqrt_two_pi :
    Tendsto stirlingLog atTop (nhds (Real.log (Real.sqrt (2 * Real.pi)))) ∧
    ∀ n : ℕ, 1 ≤ n →
      1 / (12 * (n : ℝ) + 1) < stirlingLog n - Real.log (Real.sqrt (2 * Real.pi)) ∧
      stirlingLog n - Real.log (Real.sqrt (2 * Real.pi)) < 1 / (12 * (n : ℝ)) := by
  obtain ⟨C, hC_lim, hC_bounds⟩ := stirlingLog_converges
  have hC_eq : C = Real.log (Real.sqrt (2 * Real.pi)) := by
    let S : ℕ → ℝ := fun n => Real.exp (stirlingLog n)
    have hS_lim : Tendsto S atTop (nhds (Real.exp C)) :=
      (Real.continuous_exp.tendsto C).comp hC_lim
    have hS2_lim : Tendsto (fun n => S (2 * n)) atTop (nhds (Real.exp C)) :=
      hS_lim.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
    have hlhs_lim : Tendsto (fun n => ((S n) ^ 2 / S (2 * n)) ^ 2) atTop (nhds ((Real.exp C) ^ 2)) := by
      have hdiv := (hS_lim.pow 2).div hS2_lim (ne_of_gt (Real.exp_pos C))
      have hsq := hdiv.pow 2
      have hsimp : ((Real.exp C) ^ 2 / Real.exp C) ^ 2 = (Real.exp C) ^ 2 := by
        have hne : Real.exp C ≠ 0 := ne_of_gt (Real.exp_pos C)
        field_simp [hne]
      rwa [hsimp] at hsq
    have hrhs_lim : Tendsto (fun n : ℕ =>
        2 * (((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2) ^ 2 / (((2 * n).factorial : ℝ) ^ 2 * (n : ℝ))))
        atTop (nhds (2 * Real.pi)) :=
      wallis_product_tendsto.const_mul 2
    have heq_ev : (fun n => ((S n) ^ 2 / S (2 * n)) ^ 2) =ᶠ[atTop]
        (fun n : ℕ =>
          2 * (((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2) ^ 2 / (((2 * n).factorial : ℝ) ^ 2 * (n : ℝ)))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp only [S]
      rw [exp_stirlingLog_eq hn, exp_stirlingLog_eq (by omega : 1 ≤ 2 * n)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2n_pow : ((2 * n : ℕ) : ℝ) ^ (2 * n) = (4 : ℝ) ^ n * ((n : ℝ) ^ n) ^ 2 := by
        push_cast
        rw [mul_pow, pow_mul, mul_comm 2 n, pow_mul]
        norm_num
      have h2n_exp : Real.exp (-((2 * n : ℕ) : ℝ)) = (Real.exp (-(n : ℝ))) ^ 2 := by
        push_cast
        rw [← Real.exp_nat_mul]
        congr 1; ring
      have h2n_sqrt : Real.sqrt ((2 * n : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt (n : ℝ) := by
        push_cast
        exact Real.sqrt_mul (by norm_num) (n : ℝ)
      rw [h2n_pow, h2n_exp, h2n_sqrt]
      have h1 : (n : ℝ) ^ n ≠ 0 := by positivity
      have h2 : Real.exp (-(n : ℝ)) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have h3 : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
      have h4 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have h5 : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h6 : (4 : ℝ) ^ n ≠ 0 := by positivity
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqn : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
      field_simp [h1, h2, h3, h4, h5, h6]
      rw [hsq2, hsqn]
    have hexp_sq : (Real.exp C) ^ 2 = 2 * Real.pi :=
      tendsto_nhds_unique (hlhs_lim.congr' heq_ev) hrhs_lim
    have hexp_eq : Real.exp C = Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_sq (le_of_lt (Real.exp_pos C)), hexp_sq]
    rw [← hexp_eq, Real.log_exp]
  rw [← hC_eq]
  exact ⟨hC_lim, hC_bounds⟩

/-! ## Section 5: Robbins' Sharp Bounds (1955), Stirling's Formula (1730), & Central Binomials -/

/-- Auxiliary identity: `√(2πn) * (n / e)^n = √(2π) * n^n * e^(-n) * √n` for `n ≥ 1`. -/
lemma stirling_main_term_eq {n : ℕ} (_hn : 1 ≤ n) :
    Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n =
      Real.sqrt (2 * Real.pi) * ((n : ℝ) ^ n * Real.exp (-(n : ℝ)) * Real.sqrt (n : ℝ)) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [Real.sqrt_mul h2pi, div_pow, ← Real.exp_nat_mul, mul_one, div_eq_mul_inv, ← Real.exp_neg]
  ring

/-- **Robbins' Sharp Double-Sided Stirling Inequality (1955)**:
    For every integer `n ≥ 1`,
    `√(2π n) (n / e)^n exp(1/(12n+1)) < n! < √(2π n) (n / e)^n exp(1/(12n))`. -/
theorem stirling_robbins_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
      Real.exp (1 / (12 * (n : ℝ) + 1)) < (n.factorial : ℝ) ∧
    (n.factorial : ℝ) <
    Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
      Real.exp (1 / (12 * (n : ℝ))) := by
  obtain ⟨hlo, hup⟩ := stirlingLog_tendsto_log_sqrt_two_pi.2 n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_pos : 0 < (n : ℝ) ^ n * Real.exp (-(n : ℝ)) * Real.sqrt (n : ℝ) := by positivity
  have hsqrt2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hexp_diff : Real.exp (stirlingLog n - Real.log (Real.sqrt (2 * Real.pi))) =
      (n.factorial : ℝ) / (Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
    rw [Real.exp_sub, Real.exp_log hsqrt2pi_pos, exp_stirlingLog_eq hn, stirling_main_term_eq hn]
    rw [div_div, mul_comm (Real.sqrt (2 * Real.pi))]
  have hM_pos : 0 < Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
    rw [stirling_main_term_eq hn]; positivity
  constructor
  · have h1 := Real.exp_lt_exp.mpr hlo
    rw [hexp_diff, lt_div_iff₀ hM_pos] at h1
    linarith
  · have h2 := Real.exp_lt_exp.mpr hup
    rw [hexp_diff, div_lt_iff₀ hM_pos] at h2
    linarith

/-- **Stirling's Asymptotic Formula (1730)**:
    `n! / (√(2π n) * (n / e)^n) → 1` as `n → ∞`. -/
theorem stirling_asymptotic :
    Tendsto (fun n : ℕ =>
      (n.factorial : ℝ) / (Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n))
      atTop (nhds 1) := by
  have hlim : Tendsto (fun n : ℕ =>
      Real.exp (stirlingLog n - Real.log (Real.sqrt (2 * Real.pi)))) atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ => stirlingLog n - Real.log (Real.sqrt (2 * Real.pi))) atTop (nhds 0) := by
      simpa only [sub_self] using stirlingLog_tendsto_log_sqrt_two_pi.1.sub
        (tendsto_const_nhds (x := Real.log (Real.sqrt (2 * Real.pi))))
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsqrt2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.exp_sub, Real.exp_log hsqrt2pi_pos, exp_stirlingLog_eq hn, stirling_main_term_eq hn]
  rw [div_div, mul_comm (Real.sqrt (2 * Real.pi))]

/-- **Sharp Non-Asymptotic Central Binomial Bounds**:
    For every `n ≥ 1`,
    `(4^n / √(π n)) * exp(1/(24n+1) - 1/(6n)) < C(2n, n) < (4^n / √(π n)) * exp(1/(24n) - 2/(12n+1))`,
    and in particular `C(2n, n) < 4^n / √(π n)`. -/
theorem central_binom_stirling_bounds {n : ℕ} (hn : 1 ≤ n) :
    ((4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))) *
      Real.exp (1 / (24 * (n : ℝ) + 1) - 1 / (6 * (n : ℝ))) < ((2 * n).choose n : ℝ) ∧
    ((2 * n).choose n : ℝ) <
    ((4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))) *
      Real.exp (1 / (24 * (n : ℝ)) - 2 / (12 * (n : ℝ) + 1)) ∧
    ((2 * n).choose n : ℝ) < (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hn_lo, hn_up⟩ := stirling_robbins_bounds hn
  obtain ⟨h2n_lo, h2n_up⟩ := stirling_robbins_bounds (n := 2 * n) (by omega)
  have hchoose : ((2 * n).choose n : ℝ) = ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) ^ 2) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    have hR : ((2 * n).choose n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) =
        ((2 * n).factorial : ℝ) := by exact_mod_cast h
    have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hne]
    linarith
  have hmain_ratio :
      (Real.sqrt (2 * Real.pi * ((2 * n : ℕ) : ℝ)) * (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n)) /
      (Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) ^ 2 =
      (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) := by
    rw [stirling_main_term_eq (by omega : 1 ≤ 2 * n), stirling_main_term_eq hn]
    have h2n_pow : ((2 * n : ℕ) : ℝ) ^ (2 * n) = (4 : ℝ) ^ n * ((n : ℝ) ^ n) ^ 2 := by
      push_cast; rw [mul_pow, pow_mul, mul_comm 2 n, pow_mul]; norm_num
    have h2n_exp : Real.exp (-((2 * n : ℕ) : ℝ)) = (Real.exp (-(n : ℝ))) ^ 2 := by
      push_cast; rw [← Real.exp_nat_mul]; congr 1; ring
    have h2n_sqrt : Real.sqrt ((2 * n : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt (n : ℝ) := by
      push_cast; exact Real.sqrt_mul (by norm_num) (n : ℝ)
    have h2pi_sqrt : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) Real.pi
    have hpin_sqrt : Real.sqrt (Real.pi * (n : ℝ)) = Real.sqrt Real.pi * Real.sqrt (n : ℝ) :=
      Real.sqrt_mul (le_of_lt Real.pi_pos) (n : ℝ)
    rw [h2n_pow, h2n_exp, h2n_sqrt, h2pi_sqrt, hpin_sqrt]
    have h1 : (n : ℝ) ^ n ≠ 0 := by positivity
    have h2 : Real.exp (-(n : ℝ)) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have h3 : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
    have h4 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have h5 : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    field_simp [h1, h2, h3, h4, h5]
  let M1 : ℝ := Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n
  let M2 : ℝ := Real.sqrt (2 * Real.pi * ((2 * n : ℕ) : ℝ)) * (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n)
  have hM1_pos : 0 < M1 := by dsimp only [M1]; rw [stirling_main_term_eq hn]; positivity
  have hM2_pos : 0 < M2 := by dsimp only [M2]; rw [stirling_main_term_eq (by omega : 1 ≤ 2 * n)]; positivity
  have hfac_pos : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hlo_sq : (M1 * Real.exp (1 / (12 * (n : ℝ) + 1))) ^ 2 < (n.factorial : ℝ) ^ 2 := by
    have hpos : 0 < M1 * Real.exp (1 / (12 * (n : ℝ) + 1)) := mul_pos hM1_pos (Real.exp_pos _)
    change M1 * Real.exp (1 / (12 * (n : ℝ) + 1)) < (n.factorial : ℝ) at hn_lo
    nlinarith
  have hup_sq : (n.factorial : ℝ) ^ 2 < (M1 * Real.exp (1 / (12 * (n : ℝ)))) ^ 2 := by
    have hpos : 0 < M1 * Real.exp (1 / (12 * (n : ℝ))) := mul_pos hM1_pos (Real.exp_pos _)
    change (n.factorial : ℝ) < M1 * Real.exp (1 / (12 * (n : ℝ))) at hn_up
    nlinarith
  have hpart1 : ((4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))) *
      Real.exp (1 / (24 * (n : ℝ) + 1) - 1 / (6 * (n : ℝ))) < ((2 * n).choose n : ℝ) := by
    rw [hchoose, ← hmain_ratio]
    have h1 : M2 * Real.exp (1 / (12 * ((2 * n : ℕ) : ℝ) + 1)) /
        (M1 * Real.exp (1 / (12 * (n : ℝ)))) ^ 2 < ((2 * n).factorial : ℝ) / (n.factorial : ℝ) ^ 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      exact mul_lt_mul'' h2n_lo hup_sq (by positivity) (by positivity)
    have hsimp : M2 * Real.exp (1 / (12 * ((2 * n : ℕ) : ℝ) + 1)) /
        (M1 * Real.exp (1 / (12 * (n : ℝ)))) ^ 2 =
        (M2 / M1 ^ 2) * Real.exp (1 / (24 * (n : ℝ) + 1) - 1 / (6 * (n : ℝ))) := by
      have hexp2 : (Real.exp (1 / (12 * (n : ℝ)))) ^ 2 = Real.exp (1 / (6 * (n : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [mul_pow, hexp2, Real.exp_sub]
      push_cast
      have hcast : 12 * (2 * (n : ℝ)) + 1 = 24 * (n : ℝ) + 1 := by ring
      rw [hcast]
      ring
    rwa [hsimp] at h1
  have hpart2 : ((2 * n).choose n : ℝ) <
      ((4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))) *
      Real.exp (1 / (24 * (n : ℝ)) - 2 / (12 * (n : ℝ) + 1)) := by
    rw [hchoose, ← hmain_ratio]
    have h2 : ((2 * n).factorial : ℝ) / (n.factorial : ℝ) ^ 2 <
        M2 * Real.exp (1 / (12 * ((2 * n : ℕ) : ℝ))) /
        (M1 * Real.exp (1 / (12 * (n : ℝ) + 1))) ^ 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      exact mul_lt_mul'' h2n_up hlo_sq (by positivity) (by positivity)
    have hsimp : M2 * Real.exp (1 / (12 * ((2 * n : ℕ) : ℝ))) /
        (M1 * Real.exp (1 / (12 * (n : ℝ) + 1))) ^ 2 =
        (M2 / M1 ^ 2) * Real.exp (1 / (24 * (n : ℝ)) - 2 / (12 * (n : ℝ) + 1)) := by
      have hexp2 : (Real.exp (1 / (12 * (n : ℝ) + 1))) ^ 2 = Real.exp (2 / (12 * (n : ℝ) + 1)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [mul_pow, hexp2, Real.exp_sub]
      push_cast
      have hcast : 12 * (2 * (n : ℝ)) = 24 * (n : ℝ) := by ring
      rw [hcast]
      ring
    rwa [hsimp] at h2
  have hpart3 : ((2 * n).choose n : ℝ) < (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) := by
    have hneg : 1 / (24 * (n : ℝ)) - 2 / (12 * (n : ℝ) + 1) < 0 := by
      have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      rw [sub_lt_zero, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hexp_lt : Real.exp (1 / (24 * (n : ℝ)) - 2 / (12 * (n : ℝ) + 1)) < 1 := by
      simpa [Real.exp_zero] using Real.exp_lt_exp.mpr hneg
    have hpos : 0 < (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) := by positivity
    nlinarith
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **Central Binomial Asymptotic Formula**:
    `C(2n, n) / (4^n / √(π n)) → 1` as `n → ∞`. -/
theorem central_binom_asymptotic :
    Tendsto (fun n : ℕ => ((2 * n).choose n : ℝ) / ((4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))))
      atTop (nhds 1) := by
  have hlo_lim : Tendsto (fun n : ℕ =>
      Real.exp (1 / (24 * (n : ℝ) + 1) - 1 / (6 * (n : ℝ)))) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 / (24 * (n : ℝ) + 1)) atTop (nhds 0) := by
      have hinf : Tendsto (fun n : ℕ => 24 * (n : ℝ) + 1) atTop atTop :=
        (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop).atTop_add
          tendsto_const_nhds
      exact (tendsto_inv_atTop_zero.comp hinf).congr fun n => (one_div _).symm
    have h2 : Tendsto (fun n : ℕ => 1 / (6 * (n : ℝ))) atTop (nhds 0) := by
      have hinf : Tendsto (fun n : ℕ => 6 * (n : ℝ)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
      exact (tendsto_inv_atTop_zero.comp hinf).congr fun n => (one_div _).symm
    have hsub : Tendsto (fun n : ℕ => 1 / (24 * (n : ℝ) + 1) - 1 / (6 * (n : ℝ))) atTop (nhds 0) := by
      simpa only [sub_zero] using h1.sub h2
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have h := (central_binom_stirling_bounds hn).1
    rw [le_div_iff₀ hpos]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have h := (central_binom_stirling_bounds hn).2.2
    rw [div_le_one hpos]
    exact le_of_lt h

end StirlingRobbins
