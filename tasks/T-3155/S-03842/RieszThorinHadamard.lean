import Mathlib

/-!
# Hadamard Three-Lines (1896), Riesz-Thorin Interpolation (1927/1939), Schur Test & Hausdorff-Young
-/

open Filter Topology

namespace RieszThorinHadamard

/-! ## Section 1: Hadamard's Three-Lines Theorem (1896) -/

/-- Closed vertical strip `{z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1}`. -/
def closedStrip : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1}

/-- Open vertical strip `{z : ℂ | 0 < z.re ∧ z.re < 1}`. -/
def openStrip : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1}

/-- Hadamard's Three-Lines Theorem (1896). -/
theorem hadamard_three_lines {f : ℂ → ℂ} {M₀ M₁ B : ℝ}
    (hM0_pos : 0 < M₀) (hM1_pos : 0 < M₁) (hB_nn : 0 ≤ B)
    (hf_cont : ContinuousOn f closedStrip)
    (hf_diff : DifferentiableOn ℂ f openStrip)
    (hf_bdd : ∀ z ∈ closedStrip, ‖f z‖ ≤ B)
    (hM0 : ∀ y : ℝ, ‖f (Complex.I * (y : ℂ))‖ ≤ M₀)
    (hM1 : ∀ y : ℝ, ‖f (1 + Complex.I * (y : ℂ))‖ ≤ M₁)
    {z : ℂ} (hz : z ∈ closedStrip) :
    ‖f z‖ ≤ M₀ ^ (1 - z.re) * M₁ ^ z.re := by
  have hbound_eps : ∀ ε : ℝ, 0 < ε →
      ‖f z‖ * Real.exp ((z.re - 1) * Real.log M₀ - z.re * Real.log M₁ +
        ε * (z.re ^ 2 - z.im ^ 2 - 1)) ≤ 1 := by
    intro ε hε
    let g : ℂ → ℂ := fun w =>
      f w * Complex.exp ((w - 1) * (Real.log M₀ : ℂ) - w * (Real.log M₁ : ℂ) +
        (ε : ℂ) * (w ^ 2 - 1))
    have hre_exp : ∀ w : ℂ,
        ((w - 1) * (Real.log M₀ : ℂ) - w * (Real.log M₁ : ℂ) + (ε : ℂ) * (w ^ 2 - 1)).re =
        (w.re - 1) * Real.log M₀ - w.re * Real.log M₁ + ε * (w.re ^ 2 - w.im ^ 2 - 1) := by
      intro w
      simp [sq]
    have hnorm_g : ∀ w : ℂ,
        ‖g w‖ = ‖f w‖ * Real.exp ((w.re - 1) * Real.log M₀ - w.re * Real.log M₁ +
          ε * (w.re ^ 2 - w.im ^ 2 - 1)) := by
      intro w
      dsimp only [g]
      rw [norm_mul, Complex.norm_exp, hre_exp]
    let C : ℝ := |Real.log M₀| + |Real.log M₁|
    let K : ℝ := (B + 1) * Real.exp C
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    obtain ⟨R₀, hR₀⟩ := exists_nat_gt (max (|z.im| + 1) (Real.sqrt (max 0 (Real.log K / ε)) + 1))
    let R : ℝ := (R₀ : ℝ) + 1
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    have hR_gt_im : |z.im| < R := by
      have h1 : |z.im| + 1 < (R₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hR₀
      dsimp only [R]; linarith
    have hR_sq : Real.log K / ε ≤ R ^ 2 := by
      have h1 : Real.sqrt (max 0 (Real.log K / ε)) + 1 < (R₀ : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hR₀
      have h2 : Real.sqrt (max 0 (Real.log K / ε)) ≤ R := by dsimp only [R]; linarith
      have h3 : max 0 (Real.log K / ε) ≤ R ^ 2 := by
        calc max 0 (Real.log K / ε)
            = (Real.sqrt (max 0 (Real.log K / ε))) ^ 2 := (Real.sq_sqrt (le_max_left _ _)).symm
          _ ≤ R ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (max 0 (Real.log K / ε))]) h2
      exact le_trans (le_max_right _ _) h3
    let U : Set ℂ := {w : ℂ | 0 < w.re ∧ w.re < 1 ∧ -R < w.im ∧ w.im < R}
    let Ucl : Set ℂ := {w : ℂ | 0 ≤ w.re ∧ w.re ≤ 1 ∧ -R ≤ w.im ∧ w.im ≤ R}
    have hU_open : IsOpen U := by
      have h1 : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      have h2 : IsOpen {w : ℂ | w.re < 1} := isOpen_lt Complex.continuous_re continuous_const
      have h3 : IsOpen {w : ℂ | -R < w.im} := isOpen_lt continuous_const Complex.continuous_im
      have h4 : IsOpen {w : ℂ | w.im < R} := isOpen_lt Complex.continuous_im continuous_const
      simpa only [U, Set.ofPred_and] using h1.inter (h2.inter (h3.inter h4))
    have hUcl_closed : IsClosed Ucl := by
      have h1 : IsClosed {w : ℂ | 0 ≤ w.re} := isClosed_le continuous_const Complex.continuous_re
      have h2 : IsClosed {w : ℂ | w.re ≤ 1} := isClosed_le Complex.continuous_re continuous_const
      have h3 : IsClosed {w : ℂ | -R ≤ w.im} := isClosed_le continuous_const Complex.continuous_im
      have h4 : IsClosed {w : ℂ | w.im ≤ R} := isClosed_le Complex.continuous_im continuous_const
      simpa only [Ucl, Set.ofPred_and] using h1.inter (h2.inter (h3.inter h4))
    have hU_sub_Ucl : U ⊆ Ucl := fun w hw =>
      ⟨le_of_lt hw.1, le_of_lt hw.2.1, le_of_lt hw.2.2.1, le_of_lt hw.2.2.2⟩
    have hcl_sub : closure U ⊆ Ucl := closure_minimal hU_sub_Ucl hUcl_closed
    have hUcl_sub_strip : Ucl ⊆ closedStrip := fun w hw => ⟨hw.1, hw.2.1⟩
    have hU_sub_openStrip : U ⊆ openStrip := fun w hw => ⟨hw.1, hw.2.1⟩
    have hU_bdd : Bornology.IsBounded U := by
      refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1 + R, fun w hw => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hre : |w.re| ≤ 1 := abs_le.mpr ⟨by linarith [hw.1], le_of_lt hw.2.1⟩
      have him : |w.im| ≤ R := abs_le.mpr ⟨le_of_lt hw.2.2.1, le_of_lt hw.2.2.2⟩
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ 1 + R := by linarith
    have hz_cl : z ∈ closure U := by
      rw [Metric.mem_closure_iff]
      intro δ hδ
      let t : ℝ := min (δ / 2) (1 / 4)
      have ht_pos : 0 < t := lt_min (half_pos hδ) (by norm_num)
      have ht_le : t ≤ 1 / 4 := min_le_right _ _
      let x' : ℝ := if z.re ≤ 1 / 2 then z.re + t else z.re - t
      let w : ℂ := ⟨x', z.im⟩
      have hwU : w ∈ U := by
        refine ⟨?_, ?_, (abs_lt.mp hR_gt_im).1, (abs_lt.mp hR_gt_im).2⟩
        · dsimp only [w, x']; split_ifs <;> linarith [hz.1, hz.2]
        · dsimp only [w, x']; split_ifs <;> linarith [hz.1, hz.2]
      refine ⟨w, hwU, ?_⟩
      have hdiff : z - w = ((z.re - x' : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [w]
      rw [Complex.dist_eq, hdiff, Complex.norm_real, Real.norm_eq_abs]
      have habs : |z.re - x'| = t := by
        dsimp only [x']
        split_ifs
        · rw [show z.re - (z.re + t) = -t by ring, abs_neg, abs_of_pos ht_pos]
        · rw [show z.re - (z.re - t) = t by ring, abs_of_pos ht_pos]
      rw [habs]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hexp_diff : Differentiable ℂ (fun w : ℂ =>
        Complex.exp ((w - 1) * (Real.log M₀ : ℂ) - w * (Real.log M₁ : ℂ) +
          (ε : ℂ) * (w ^ 2 - 1))) := by
      refine Complex.differentiable_exp.comp ?_
      refine (((differentiable_id.sub (differentiable_const 1)).mul (differentiable_const _)).sub
        (differentiable_id.mul (differentiable_const _))).add
        ((differentiable_const _).mul ((differentiable_id.pow 2).sub (differentiable_const 1)))
    have hg_dc : DiffContOnCl ℂ g U := by
      refine ⟨?_, ?_⟩
      · exact (hf_diff.mono hU_sub_openStrip).mul hexp_diff.differentiableOn
      · exact (hf_cont.mono (Set.Subset.trans hcl_sub hUcl_sub_strip)).mul
          hexp_diff.continuous.continuousOn
    have hg_front : ∀ w ∈ frontier U, ‖g w‖ ≤ 1 := by
      intro w hw
      have hw_cl : w ∈ Ucl := hcl_sub hw.1
      have hw_notU : w ∉ U := by have h2 := hw.2; rwa [hU_open.interior_eq] at h2
      rw [hnorm_g]
      have hre_sq : w.re ^ 2 - 1 ≤ 0 := by nlinarith [hw_cl.1, hw_cl.2.1]
      have hcase : w.re = 0 ∨ w.re = 1 ∨ w.im ^ 2 = R ^ 2 := by
        by_contra hnone
        push Not at hnone
        have him_ne_neg : w.im ≠ -R := fun h => hnone.2.2 (by rw [h, neg_sq])
        have him_ne_pos : w.im ≠ R := fun h => hnone.2.2 (by rw [h])
        exact hw_notU ⟨lt_of_le_of_ne hw_cl.1 (Ne.symm hnone.1),
          lt_of_le_of_ne hw_cl.2.1 hnone.2.1,
          lt_of_le_of_ne hw_cl.2.2.1 (Ne.symm him_ne_neg),
          lt_of_le_of_ne hw_cl.2.2.2 him_ne_pos⟩
      rcases hcase with h0 | h1 | hR2
      · -- Left vertical line `w.re = 0`
        have hw_eq : w = Complex.I * (w.im : ℂ) := by
          apply Complex.ext <;> simp [h0]
        have hf_le : ‖f w‖ ≤ M₀ := hw_eq ▸ hM0 w.im
        have hexp_le : Real.exp ((0 - 1) * Real.log M₀ - 0 * Real.log M₁ +
            ε * (0 ^ 2 - w.im ^ 2 - 1)) ≤ M₀⁻¹ := by
          rw [show (0 - 1) * Real.log M₀ - 0 * Real.log M₁ + ε * (0 ^ 2 - w.im ^ 2 - 1) =
              -Real.log M₀ + (-ε * (w.im ^ 2 + 1)) by ring,
            Real.exp_add, Real.exp_neg, Real.exp_log hM0_pos]
          have hle1 : Real.exp (-ε * (w.im ^ 2 + 1)) ≤ 1 := by
            rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg w.im]
          calc M₀⁻¹ * Real.exp (-ε * (w.im ^ 2 + 1)) ≤ M₀⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left hle1 (by positivity)
            _ = M₀⁻¹ := mul_one _
        rw [h0]
        calc ‖f w‖ * Real.exp ((0 - 1) * Real.log M₀ - 0 * Real.log M₁ +
              ε * (0 ^ 2 - w.im ^ 2 - 1))
            ≤ M₀ * M₀⁻¹ := mul_le_mul hf_le hexp_le (le_of_lt (Real.exp_pos _)) (le_of_lt hM0_pos)
          _ = 1 := mul_inv_cancel₀ (ne_of_gt hM0_pos)
      · -- Right vertical line `w.re = 1`
        have hw_eq : w = 1 + Complex.I * (w.im : ℂ) := by
          apply Complex.ext <;> simp [h1]
        have hf_le : ‖f w‖ ≤ M₁ := hw_eq ▸ hM1 w.im
        have hexp_le : Real.exp ((1 - 1) * Real.log M₀ - 1 * Real.log M₁ +
            ε * (1 ^ 2 - w.im ^ 2 - 1)) ≤ M₁⁻¹ := by
          rw [show (1 - 1) * Real.log M₀ - 1 * Real.log M₁ + ε * (1 ^ 2 - w.im ^ 2 - 1) =
              -Real.log M₁ + (-ε * w.im ^ 2) by ring,
            Real.exp_add, Real.exp_neg, Real.exp_log hM1_pos]
          have hle1 : Real.exp (-ε * w.im ^ 2) ≤ 1 := by
            rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg w.im]
          calc M₁⁻¹ * Real.exp (-ε * w.im ^ 2) ≤ M₁⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left hle1 (by positivity)
            _ = M₁⁻¹ := mul_one _
        rw [h1]
        calc ‖f w‖ * Real.exp ((1 - 1) * Real.log M₀ - 1 * Real.log M₁ +
              ε * (1 ^ 2 - w.im ^ 2 - 1))
            ≤ M₁ * M₁⁻¹ := mul_le_mul hf_le hexp_le (le_of_lt (Real.exp_pos _)) (le_of_lt hM1_pos)
          _ = 1 := mul_inv_cancel₀ (ne_of_gt hM1_pos)
      · -- Top and bottom horizontal lines `w.im ^ 2 = R ^ 2`
        have hlin : (w.re - 1) * Real.log M₀ - w.re * Real.log M₁ ≤ C := by
          have h0' : (w.re - 1) * Real.log M₀ ≤ |Real.log M₀| := by
            calc (w.re - 1) * Real.log M₀ ≤ |(w.re - 1) * Real.log M₀| := le_abs_self _
              _ = |w.re - 1| * |Real.log M₀| := abs_mul _ _
              _ ≤ 1 * |Real.log M₀| := mul_le_mul_of_nonneg_right
                  (abs_le.mpr ⟨by linarith [hw_cl.1], by linarith [hw_cl.2.1]⟩) (abs_nonneg _)
              _ = |Real.log M₀| := one_mul _
          have h1' : -(w.re * Real.log M₁) ≤ |Real.log M₁| := by
            calc -(w.re * Real.log M₁) ≤ |w.re * Real.log M₁| := neg_le_abs _
              _ = |w.re| * |Real.log M₁| := abs_mul _ _
              _ ≤ 1 * |Real.log M₁| := mul_le_mul_of_nonneg_right
                  (abs_le.mpr ⟨by linarith [hw_cl.1], hw_cl.2.1⟩) (abs_nonneg _)
              _ = |Real.log M₁| := one_mul _
          dsimp only [C]; linarith
        have hfb : ‖f w‖ ≤ B + 1 := le_trans (hf_bdd w (hUcl_sub_strip hw_cl)) (by linarith)
        have hεR : Real.log K ≤ ε * R ^ 2 := (div_le_iff₀ hε).mp hR_sq |> fun h => by linarith
        have hexp_arg : (w.re - 1) * Real.log M₀ - w.re * Real.log M₁ +
            ε * (w.re ^ 2 - w.im ^ 2 - 1) ≤ C - Real.log K := by
          rw [hR2]; nlinarith
        calc ‖f w‖ * Real.exp ((w.re - 1) * Real.log M₀ - w.re * Real.log M₁ +
              ε * (w.re ^ 2 - w.im ^ 2 - 1))
            ≤ (B + 1) * Real.exp (C - Real.log K) :=
              mul_le_mul hfb (Real.exp_le_exp.mpr hexp_arg) (le_of_lt (Real.exp_pos _)) (by linarith)
          _ = (B + 1) * (Real.exp C / K) := by rw [Real.exp_sub, Real.exp_log hK_pos]
          _ = 1 := by dsimp only [K]; field_simp [ne_of_gt hK_pos]
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hg_dc hg_front hz_cl
    rwa [hnorm_g] at hmax
  have htend : Tendsto (fun ε : ℝ =>
      ‖f z‖ * Real.exp ((z.re - 1) * Real.log M₀ - z.re * Real.log M₁ +
        ε * (z.re ^ 2 - z.im ^ 2 - 1))) (𝓝[>] 0)
      (nhds (‖f z‖ * Real.exp ((z.re - 1) * Real.log M₀ - z.re * Real.log M₁))) := by
    have hcont : Continuous (fun ε : ℝ =>
        ‖f z‖ * Real.exp ((z.re - 1) * Real.log M₀ - z.re * Real.log M₁ +
          ε * (z.re ^ 2 - z.im ^ 2 - 1))) :=
      continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.add (continuous_id.mul continuous_const)))
    have h0 := hcont.continuousAt (x := 0)
    have h0' : Tendsto (fun ε : ℝ =>
        ‖f z‖ * Real.exp ((z.re - 1) * Real.log M₀ - z.re * Real.log M₁ +
          ε * (z.re ^ 2 - z.im ^ 2 - 1))) (𝓝[>] 0)
        (nhds (‖f z‖ * Real.exp ((z.re - 1) * Real.log M₀ - z.re * Real.log M₁ +
          0 * (z.re ^ 2 - z.im ^ 2 - 1)))) :=
      h0.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul, add_zero] using h0'
  have hlim_le : ‖f z‖ * Real.exp ((z.re - 1) * Real.log M₀ - z.re * Real.log M₁) ≤ 1 :=
    le_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε => hbound_eps ε hε)
  have hpos_factor : 0 < Real.exp ((1 - z.re) * Real.log M₀ + z.re * Real.log M₁) :=
    Real.exp_pos _
  have hprod_eq : Real.exp ((z.re - 1) * Real.log M₀ - z.re * Real.log M₁) *
      Real.exp ((1 - z.re) * Real.log M₀ + z.re * Real.log M₁) = 1 := by
    rw [← Real.exp_add]
    have : (z.re - 1) * Real.log M₀ - z.re * Real.log M₁ +
        ((1 - z.re) * Real.log M₀ + z.re * Real.log M₁) = 0 := by ring
    rw [this, Real.exp_zero]
  have hrpow_eq : M₀ ^ (1 - z.re) * M₁ ^ z.re =
      Real.exp ((1 - z.re) * Real.log M₀ + z.re * Real.log M₁) := by
    rw [Real.rpow_def_of_pos hM0_pos, Real.rpow_def_of_pos hM1_pos, ← Real.exp_add]
    congr 1; ring
  rw [hrpow_eq]
  have hmul := mul_le_mul_of_nonneg_right hlim_le (le_of_lt hpos_factor)
  rw [mul_assoc, hprod_eq, mul_one, one_mul] at hmul
  exact hmul

/-! ## Section 2: Discrete Weighted `L^p` Spaces & Exact Hölder Duality -/

/-- Weighted `L^p` norm on `Fin m → ℂ` parameterized by reciprocal exponent `α = 1 / p ∈ [0, 1]`
    (`α = 0` corresponds to `L^∞`, and `0 < α ≤ 1` corresponds to `p = 1 / α ∈ [1, ∞)`). -/
noncomputable def lpNorm {m : ℕ} [NeZero m] (μ : Fin m → ℝ) (α : ℝ) (u : Fin m → ℂ) : ℝ :=
  if α = 0 then
    Finset.univ.sup' Finset.univ_nonempty (fun j => ‖u j‖)
  else
    (∑ j : Fin m, μ j * ‖u j‖ ^ (1 / α)) ^ α

lemma lpNorm_nonneg {m : ℕ} [NeZero m] {μ : Fin m → ℝ} (hμ : ∀ j, 0 < μ j)
    {α : ℝ} (_hα : 0 ≤ α) (u : Fin m → ℂ) : 0 ≤ lpNorm μ α u := by
  unfold lpNorm
  split_ifs with h0
  · obtain ⟨j₀, _⟩ := Finset.univ_nonempty (α := Fin m)
    exact le_trans (norm_nonneg (u j₀)) (Finset.le_sup' (fun j => ‖u j‖) (Finset.mem_univ j₀))
  · exact Real.rpow_nonneg (Finset.sum_nonneg fun j _ =>
      mul_nonneg (le_of_lt (hμ j)) (Real.rpow_nonneg (norm_nonneg _) _)) _

lemma lpNorm_zero {m : ℕ} [NeZero m] (μ : Fin m → ℝ) {α : ℝ} (_hα : 0 ≤ α) :
    lpNorm μ α 0 = 0 := by
  unfold lpNorm
  split_ifs with h0
  · apply le_antisymm
    · exact Finset.sup'_le _ _ fun j _ => by simp
    · obtain ⟨j₀, _⟩ := Finset.univ_nonempty (α := Fin m)
      exact le_trans (by simp) (Finset.le_sup' (fun j => ‖(0 : Fin m → ℂ) j‖) (Finset.mem_univ j₀))
  · have hinv_ne : α⁻¹ ≠ 0 := inv_ne_zero h0
    simp [Real.zero_rpow hinv_ne, Real.zero_rpow h0]

lemma lpNorm_eq_zero_iff {m : ℕ} [NeZero m] {μ : Fin m → ℝ} (hμ : ∀ j, 0 < μ j)
    {α : ℝ} (hα : 0 ≤ α) (u : Fin m → ℂ) : lpNorm μ α u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext j
    unfold lpNorm at h
    split_ifs at h with h0
    · have hle : ‖u j‖ ≤ 0 := by
        rw [← h]
        exact Finset.le_sup' (fun i => ‖u i‖) (Finset.mem_univ j)
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    · have hpos : 0 < α := lt_of_le_of_ne hα (Ne.symm h0)
      have hsum_nn : 0 ≤ ∑ i : Fin m, μ i * ‖u i‖ ^ (1 / α) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hμ i)) (Real.rpow_nonneg (norm_nonneg _) _)
      have hsum0 : ∑ i : Fin m, μ i * ‖u i‖ ^ (1 / α) = 0 := by
        by_contra hne
        have hsum_pos : 0 < ∑ i : Fin m, μ i * ‖u i‖ ^ (1 / α) := lt_of_le_of_ne hsum_nn (Ne.symm hne)
        exact ne_of_gt (Real.rpow_pos_of_pos hsum_pos α) h
      have hterm0 : μ j * ‖u j‖ ^ (1 / α) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          mul_nonneg (le_of_lt (hμ i)) (Real.rpow_nonneg (norm_nonneg _) _)).mp hsum0 j (Finset.mem_univ j)
      have hrpow0 : ‖u j‖ ^ (1 / α) = 0 := (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt (hμ j))
      by_contra huj
      have hnpos : 0 < ‖u j‖ := norm_pos_iff.mpr huj
      exact ne_of_gt (Real.rpow_pos_of_pos hnpos (1 / α)) hrpow0
  · rintro rfl; exact lpNorm_zero μ hα

lemma lpNorm_smul {m : ℕ} [NeZero m] {μ : Fin m → ℝ} (hμ : ∀ j, 0 < μ j)
    {α : ℝ} (hα : 0 ≤ α) (c : ℂ) (u : Fin m → ℂ) :
    lpNorm μ α (c • u) = ‖c‖ * lpNorm μ α u := by
  unfold lpNorm
  split_ifs with h0
  · apply le_antisymm
    · refine Finset.sup'_le _ _ fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i => ‖u i‖) (Finset.mem_univ j)) (norm_nonneg c)
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ‖u i‖)
      rw [hj₀]
      have hle := Finset.le_sup' (fun i => ‖(c • u) i‖) (Finset.mem_univ j₀)
      simpa only [Pi.smul_apply, smul_eq_mul, norm_mul] using hle
  · have hpos : 0 < α := lt_of_le_of_ne hα (Ne.symm h0)
    have hsum_eq : ∑ j : Fin m, μ j * ‖(c • u) j‖ ^ (1 / α) =
        ‖c‖ ^ (1 / α) * ∑ j : Fin m, μ j * ‖u j‖ ^ (1 / α) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
      rw [Real.mul_rpow (norm_nonneg c) (norm_nonneg (u j))]
      ring
    rw [hsum_eq, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) _)
      (Finset.sum_nonneg fun j _ => mul_nonneg (le_of_lt (hμ j)) (Real.rpow_nonneg (norm_nonneg _) _)),
      ← Real.rpow_mul (norm_nonneg c), one_div_mul_cancel h0, Real.rpow_one]

/-- **Discrete Weighted Hölder Inequality** for ALL `α ∈ [0, 1]` (including endpoints `0` and `1`). -/
theorem holder_weighted {m : ℕ} [NeZero m] {μ : Fin m → ℝ} (hμ : ∀ j, 0 < μ j)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (u v : Fin m → ℂ) :
    ‖∑ j : Fin m, (μ j : ℂ) * u j * v j‖ ≤ lpNorm μ α u * lpNorm μ (1 - α) v := by
  have htri : ‖∑ j : Fin m, (μ j : ℂ) * u j * v j‖ ≤ ∑ j : Fin m, μ j * ‖u j‖ * ‖v j‖ := by
    calc ‖∑ j : Fin m, (μ j : ℂ) * u j * v j‖
        ≤ ∑ j : Fin m, ‖(μ j : ℂ) * u j * v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin m, μ j * ‖u j‖ * ‖v j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hμ j))]
  refine le_trans htri ?_
  by_cases h0 : α = 0
  · subst h0
    simp only [sub_zero, lpNorm, ↓reduceIte, one_ne_zero, div_one, Real.rpow_one]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hle : ‖u j‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => ‖u i‖) :=
      Finset.le_sup' (fun i => ‖u i‖) (Finset.mem_univ j)
    have hnn : 0 ≤ μ j * ‖v j‖ := mul_nonneg (le_of_lt (hμ j)) (norm_nonneg _)
    calc μ j * ‖u j‖ * ‖v j‖ = ‖u j‖ * (μ j * ‖v j‖) := by ring
      _ ≤ (Finset.univ.sup' Finset.univ_nonempty fun i => ‖u i‖) * (μ j * ‖v j‖) :=
          mul_le_mul_of_nonneg_right hle hnn
  · by_cases h1 : α = 1
    · subst h1
      simp only [sub_self, lpNorm, one_ne_zero, ↓reduceIte, div_one, Real.rpow_one]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      have hle : ‖v j‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => ‖v i‖) :=
        Finset.le_sup' (fun i => ‖v i‖) (Finset.mem_univ j)
      exact mul_le_mul_of_nonneg_left hle (mul_nonneg (le_of_lt (hμ j)) (norm_nonneg _))
    · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm h0)
      have h1α_pos : 0 < 1 - α := sub_pos.mpr (lt_of_le_of_ne hα1 h1)
      have h1α_ne : 1 - α ≠ 0 := ne_of_gt h1α_pos
      by_cases hu0 : lpNorm μ α u = 0
      · have hu : u = 0 := (lpNorm_eq_zero_iff hμ hα0 u).mp hu0
        subst hu; simp [hu0]
      · by_cases hv0 : lpNorm μ (1 - α) v = 0
        · have hv : v = 0 := (lpNorm_eq_zero_iff hμ (le_of_lt h1α_pos) v).mp hv0
          subst hv; simp [hv0]
        · have hA_pos : 0 < lpNorm μ α u := lt_of_le_of_ne (lpNorm_nonneg hμ hα0 u) (Ne.symm hu0)
          have hB_pos : 0 < lpNorm μ (1 - α) v := lt_of_le_of_ne (lpNorm_nonneg hμ (le_of_lt h1α_pos) v) (Ne.symm hv0)
          have hsum_u : ∑ j : Fin m, μ j * (‖u j‖ / lpNorm μ α u) ^ (1 / α) = 1 := by
            have hdef : lpNorm μ α u ^ (1 / α) = ∑ j : Fin m, μ j * ‖u j‖ ^ (1 / α) := by
              unfold lpNorm
              simp only [h0, ↓reduceIte]
              rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ =>
                mul_nonneg (le_of_lt (hμ j)) (Real.rpow_nonneg (norm_nonneg _) _)),
                mul_one_div_cancel h0, Real.rpow_one]
            have hne : lpNorm μ α u ^ (1 / α) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hA_pos _)
            calc ∑ j : Fin m, μ j * (‖u j‖ / lpNorm μ α u) ^ (1 / α)
                = (∑ j : Fin m, μ j * ‖u j‖ ^ (1 / α)) / lpNorm μ α u ^ (1 / α) := by
                    rw [Finset.sum_div]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Real.div_rpow (norm_nonneg _) (le_of_lt hA_pos), mul_div_assoc]
              _ = 1 := by rw [← hdef, div_self hne]
          have hsum_v : ∑ j : Fin m, μ j * (‖v j‖ / lpNorm μ (1 - α) v) ^ (1 / (1 - α)) = 1 := by
            have hdef : lpNorm μ (1 - α) v ^ (1 / (1 - α)) = ∑ j : Fin m, μ j * ‖v j‖ ^ (1 / (1 - α)) := by
              unfold lpNorm
              simp only [h1α_ne, ↓reduceIte]
              rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ =>
                mul_nonneg (le_of_lt (hμ j)) (Real.rpow_nonneg (norm_nonneg _) _)),
                mul_one_div_cancel h1α_ne, Real.rpow_one]
            have hne : lpNorm μ (1 - α) v ^ (1 / (1 - α)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hB_pos _)
            calc ∑ j : Fin m, μ j * (‖v j‖ / lpNorm μ (1 - α) v) ^ (1 / (1 - α))
                = (∑ j : Fin m, μ j * ‖v j‖ ^ (1 / (1 - α))) / lpNorm μ (1 - α) v ^ (1 / (1 - α)) := by
                    rw [Finset.sum_div]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Real.div_rpow (norm_nonneg _) (le_of_lt hB_pos), mul_div_assoc]
              _ = 1 := by rw [← hdef, div_self hne]
          have hnorm_sum : ∑ j : Fin m, μ j * (‖u j‖ / lpNorm μ α u) * (‖v j‖ / lpNorm μ (1 - α) v) ≤ 1 := by
            calc ∑ j : Fin m, μ j * (‖u j‖ / lpNorm μ α u) * (‖v j‖ / lpNorm μ (1 - α) v)
                ≤ ∑ j : Fin m, μ j * (α * (‖u j‖ / lpNorm μ α u) ^ (1 / α) +
                    (1 - α) * (‖v j‖ / lpNorm μ (1 - α) v) ^ (1 / (1 - α))) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [mul_assoc]
                  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hμ j))
                  have ha_nn : 0 ≤ (‖u j‖ / lpNorm μ α u) ^ (1 / α) :=
                    Real.rpow_nonneg (div_nonneg (norm_nonneg _) (le_of_lt hA_pos)) _
                  have hb_nn : 0 ≤ (‖v j‖ / lpNorm μ (1 - α) v) ^ (1 / (1 - α)) :=
                    Real.rpow_nonneg (div_nonneg (norm_nonneg _) (le_of_lt hB_pos)) _
                  have hy := Real.geom_mean_le_arith_mean2_weighted (le_of_lt hα_pos)
                    (le_of_lt h1α_pos) ha_nn hb_nn (by ring)
                  rwa [← Real.rpow_mul (div_nonneg (norm_nonneg _) (le_of_lt hA_pos)),
                    one_div_mul_cancel h0, Real.rpow_one,
                    ← Real.rpow_mul (div_nonneg (norm_nonneg _) (le_of_lt hB_pos)),
                    one_div_mul_cancel h1α_ne, Real.rpow_one] at hy
              _ = α * (∑ j : Fin m, μ j * (‖u j‖ / lpNorm μ α u) ^ (1 / α)) +
                  (1 - α) * (∑ j : Fin m, μ j * (‖v j‖ / lpNorm μ (1 - α) v) ^ (1 / (1 - α))) := by
                  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                  congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
              _ = α * 1 + (1 - α) * 1 := by rw [hsum_u, hsum_v]
              _ = 1 := by ring
          have hmul := mul_le_mul_of_nonneg_right hnorm_sum (mul_nonneg (le_of_lt hA_pos) (le_of_lt hB_pos))
          rw [one_mul, Finset.sum_mul] at hmul
          refine le_trans ?_ hmul
          refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
          field_simp [ne_of_gt hA_pos, ne_of_gt hB_pos]

/-- **Exact Dual Norm Attainment**: For every `w ≠ 0` and every `α ∈ [0, 1]`,
    there exists `v` with `lpNorm μ (1 - α) v = 1` and `‖∑ j, μ j * w j * v j‖ = lpNorm μ α w`. -/
theorem lpNorm_dual_attainment {m : ℕ} [NeZero m] {μ : Fin m → ℝ} (hμ : ∀ j, 0 < μ j)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {w : Fin m → ℂ} (hw : w ≠ 0) :
    ∃ v : Fin m → ℂ, lpNorm μ (1 - α) v = 1 ∧
      ‖∑ j : Fin m, (μ j : ℂ) * w j * v j‖ = lpNorm μ α w := by
  classical
  have hnorm_pos : 0 < lpNorm μ α w :=
    lt_of_le_of_ne (lpNorm_nonneg hμ hα0 w) (Ne.symm (mt (lpNorm_eq_zero_iff hμ hα0 w).mp hw))
  by_cases h0 : α = 0
  · subst h0
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => ‖w j‖)
    have hwk_pos : 0 < ‖w k‖ := by
      unfold lpNorm at hnorm_pos; simp only [↓reduceIte] at hnorm_pos; rwa [hk] at hnorm_pos
    let v : Fin m → ℂ := fun j =>
      if j = k then ((1 / μ k : ℝ) : ℂ) * (starRingEnd ℂ (w k) / (‖w k‖ : ℂ)) else 0
    have hv_norm_k : ‖v k‖ = 1 / μ k := by
      simp only [v, ↓reduceIte, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (one_div_pos.mpr (hμ k))), Complex.norm_conj,
        Real.norm_of_nonneg (le_of_lt hwk_pos), div_self (ne_of_gt hwk_pos), mul_one]
    refine ⟨v, ?_, ?_⟩
    · simp only [sub_zero, lpNorm, one_ne_zero, ↓reduceIte, div_one, Real.rpow_one]
      rw [Finset.sum_eq_single k]
      · rw [hv_norm_k]; field_simp [ne_of_gt (hμ k)]
      · intro j _ hjk; simp [v, hjk]
      · intro hk'; exact (hk' (Finset.mem_univ k)).elim
    · rw [Finset.sum_eq_single k]
      · simp only [v, ↓reduceIte]
        have hcalc : (μ k : ℂ) * w k * (((1 / μ k : ℝ) : ℂ) * (starRingEnd ℂ (w k) / (‖w k‖ : ℂ))) =
            (‖w k‖ : ℂ) := by
          have hmul_conj : w k * starRingEnd ℂ (w k) = ((‖w k‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hμne : (μ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hμ k))
          have hwne : (‖w k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hwk_pos)
          calc (μ k : ℂ) * w k * (((1 / μ k : ℝ) : ℂ) * (starRingEnd ℂ (w k) / (‖w k‖ : ℂ)))
              = ((μ k : ℂ) * ((1 / μ k : ℝ) : ℂ)) * ((w k * starRingEnd ℂ (w k)) / (‖w k‖ : ℂ)) := by ring
            _ = 1 * (((‖w k‖ ^ 2 : ℝ) : ℂ) / (‖w k‖ : ℂ)) := by
                rw [hmul_conj, show ((1 / μ k : ℝ) : ℂ) = 1 / (μ k : ℂ) by push_cast; rfl,
                  mul_one_div_cancel hμne]
            _ = (‖w k‖ : ℂ) := by push_cast; field_simp [hwne]
        rw [hcalc, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hwk_pos)]
        unfold lpNorm; simp only [↓reduceIte, hk]
      · intro j _ hjk; simp [v, hjk]
      · intro hk'; exact (hk' (Finset.mem_univ k)).elim
  · by_cases h1 : α = 1
    · subst h1
      let v : Fin m → ℂ := fun j => if w j = 0 then 0 else starRingEnd ℂ (w j) / (‖w j‖ : ℂ)
      have hv_norm : ∀ j, ‖v j‖ = if w j = 0 then 0 else 1 := fun j => by
        dsimp only [v]
        split_ifs with hj
        · simp
        · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr hj)]
      have hex_ne : ∃ k : Fin m, w k ≠ 0 := by
        by_contra hall; push Not at hall; exact hw (funext hall)
      obtain ⟨k, hk⟩ := hex_ne
      refine ⟨v, ?_, ?_⟩
      · simp only [sub_self, lpNorm, ↓reduceIte]
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun j _ => ?_
          rw [hv_norm j]; split_ifs <;> norm_num
        · have hle := Finset.le_sup' (fun j => ‖v j‖) (Finset.mem_univ k)
          have hvk : ‖v k‖ = 1 := by rw [hv_norm k]; simp [hk]
          rwa [hvk] at hle
      · have hsum : ∑ j : Fin m, (μ j : ℂ) * w j * v j = ((∑ j : Fin m, μ j * ‖w j‖ : ℝ) : ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [v]
          split_ifs with hj
          · simp [hj]
          · have hmul_conj : w j * starRingEnd ℂ (w j) = ((‖w j‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            have hwne : (‖w j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hj)
            calc (μ j : ℂ) * w j * (starRingEnd ℂ (w j) / (‖w j‖ : ℂ))
                = (μ j : ℂ) * ((w j * starRingEnd ℂ (w j)) / (‖w j‖ : ℂ)) := by ring
              _ = (μ j : ℂ) * (‖w j‖ : ℂ) := by
                  rw [hmul_conj]; push_cast; field_simp [hwne]
        rw [hsum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ =>
          mul_nonneg (le_of_lt (hμ j)) (norm_nonneg _))]
        unfold lpNorm; simp only [one_ne_zero, ↓reduceIte, div_one, Real.rpow_one]
    · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm h0)
      have h1α_pos : 0 < 1 - α := sub_pos.mpr (lt_of_le_of_ne hα1 h1)
      have h1α_ne : 1 - α ≠ 0 := ne_of_gt h1α_pos
      let N : ℝ := lpNorm μ α w
      have hN_pos : 0 < N := hnorm_pos
      have hsum_w : ∑ j : Fin m, μ j * ‖w j‖ ^ (1 / α) = N ^ (1 / α) := by
        dsimp only [N]; unfold lpNorm; simp only [h0, ↓reduceIte]
        rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ =>
          mul_nonneg (le_of_lt (hμ j)) (Real.rpow_nonneg (norm_nonneg _) _)),
          mul_one_div_cancel h0, Real.rpow_one]
      let v : Fin m → ℂ := fun j =>
        if w j = 0 then 0
        else (((‖w j‖ / N) ^ (1 / α - 1) : ℝ) : ℂ) * (starRingEnd ℂ (w j) / (‖w j‖ : ℂ))
      have hv_norm : ∀ j, ‖v j‖ = (‖w j‖ / N) ^ (1 / α - 1) := by
        intro j
        dsimp only [v]
        split_ifs with hj
        · have hexp_pos : 0 < 1 / α - 1 := by
            rw [sub_pos, lt_div_iff₀ hα_pos]; linarith [lt_of_le_of_ne hα1 h1]
          rw [hj, norm_zero, zero_div, Real.zero_rpow (ne_of_gt hexp_pos)]
        · rw [norm_mul, norm_div, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) (le_of_lt hN_pos)) _),
            Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr hj), mul_one]
      have hexp_prod : (1 / α - 1) * (1 / (1 - α)) = 1 / α := by
        field_simp [h0, h1α_ne]
      refine ⟨v, ?_, ?_⟩
      · unfold lpNorm; simp only [h1α_ne, ↓reduceIte]
        have hsum_v : ∑ j : Fin m, μ j * ‖v j‖ ^ (1 / (1 - α)) = 1 := by
          calc ∑ j : Fin m, μ j * ‖v j‖ ^ (1 / (1 - α))
              = ∑ j : Fin m, μ j * (‖w j‖ / N) ^ (1 / α) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [hv_norm j, ← Real.rpow_mul (div_nonneg (norm_nonneg _) (le_of_lt hN_pos)), hexp_prod]
            _ = (∑ j : Fin m, μ j * ‖w j‖ ^ (1 / α)) / N ^ (1 / α) := by
                  rw [Finset.sum_div]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Real.div_rpow (norm_nonneg _) (le_of_lt hN_pos), mul_div_assoc]
            _ = 1 := by rw [hsum_w, div_self (ne_of_gt (Real.rpow_pos_of_pos hN_pos _))]
        rw [hsum_v, Real.one_rpow]
      · have hsum_pair : ∑ j : Fin m, (μ j : ℂ) * w j * v j = (N : ℂ) := by
          have hterm : ∀ j, (μ j : ℂ) * w j * v j =
              ((μ j * (‖w j‖ ^ (1 / α) / N ^ (1 / α - 1)) : ℝ) : ℂ) := by
            intro j
            dsimp only [v]
            split_ifs with hj
            · rw [hj, norm_zero, Real.zero_rpow (by positivity : 1 / α ≠ 0), zero_div, mul_zero]; simp
            · have hmul_conj : w j * starRingEnd ℂ (w j) = ((‖w j‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
              have hw_pos : 0 < ‖w j‖ := norm_pos_iff.mpr hj
              have hwne : (‖w j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hw_pos)
              have hrpow_id : (‖w j‖ / N) ^ (1 / α - 1) * ‖w j‖ = ‖w j‖ ^ (1 / α) / N ^ (1 / α - 1) := by
                rw [Real.div_rpow (le_of_lt hw_pos) (le_of_lt hN_pos), div_mul_eq_mul_div]
                congr 1
                rw [← Real.rpow_add_one (ne_of_gt hw_pos), sub_add_cancel]
              calc (μ j : ℂ) * w j * ((((‖w j‖ / N) ^ (1 / α - 1) : ℝ) : ℂ) *
                      (starRingEnd ℂ (w j) / (‖w j‖ : ℂ)))
                  = (μ j : ℂ) * ((((‖w j‖ / N) ^ (1 / α - 1) : ℝ) : ℂ) *
                      ((w j * starRingEnd ℂ (w j)) / (‖w j‖ : ℂ))) := by ring
                _ = (μ j : ℂ) * ((((‖w j‖ / N) ^ (1 / α - 1) : ℝ) : ℂ) * (‖w j‖ : ℂ)) := by
                    rw [hmul_conj]; push_cast; field_simp [hwne]
                _ = ((μ j * ((‖w j‖ / N) ^ (1 / α - 1) * ‖w j‖) : ℝ) : ℂ) := by push_cast; ring
                _ = ((μ j * (‖w j‖ ^ (1 / α) / N ^ (1 / α - 1)) : ℝ) : ℂ) := by rw [hrpow_id]
          simp_rw [hterm]
          rw [← Complex.ofReal_sum]
          congr 1
          calc ∑ j : Fin m, μ j * (‖w j‖ ^ (1 / α) / N ^ (1 / α - 1))
              = (∑ j : Fin m, μ j * ‖w j‖ ^ (1 / α)) / N ^ (1 / α - 1) := by
                  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
            _ = N ^ (1 / α) / N ^ (1 / α - 1) := by rw [hsum_w]
            _ = N := by
                  rw [← Real.rpow_sub hN_pos, show 1 / α - (1 / α - 1) = 1 by ring, Real.rpow_one]
        rw [hsum_pair, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hN_pos)]

/-! ## Section 3: Riesz–Thorin Complex Interpolation Theorem (1927/1939) -/

/-- Analytic interpolation family for a unit vector `u₀` along exponent line `(1 - z) a₀ + z a₁`. -/
private noncomputable def analyticVec {m : ℕ} (a₀ a₁ θ : ℝ) (u₀ : Fin m → ℂ) (z : ℂ) (j : Fin m) : ℂ :=
  let aθ := (1 - θ) * a₀ + θ * a₁
  if aθ = 0 then u₀ j
  else if u₀ j = 0 then 0
  else Complex.exp ((((1 - z) * (a₀ : ℂ) + z * (a₁ : ℂ)) / (aθ : ℂ)) * (Real.log ‖u₀ j‖ : ℂ)) *
    (u₀ j / (‖u₀ j‖ : ℂ))

private lemma analyticVec_props {m : ℕ} [NeZero m] {μ : Fin m → ℝ} (hμ : ∀ j, 0 < μ j)
    {a₀ a₁ θ : ℝ} (ha₀0 : 0 ≤ a₀) (ha₁0 : 0 ≤ a₁) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {u₀ : Fin m → ℂ} (hu₀ : lpNorm μ ((1 - θ) * a₀ + θ * a₁) u₀ = 1) :
    analyticVec a₀ a₁ θ u₀ (θ : ℂ) = u₀ ∧
    (∀ j, Differentiable ℂ (fun z => analyticVec a₀ a₁ θ u₀ z j)) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ closedStrip, ∀ j, ‖analyticVec a₀ a₁ θ u₀ z j‖ ≤ B) ∧
    (∀ (z : ℂ) (a : ℝ), (z.re = 0 ∧ a = a₀) ∨ (z.re = 1 ∧ a = a₁) →
      lpNorm μ a (analyticVec a₀ a₁ θ u₀ z) ≤ 1) := by
  classical
  have haθ0 : 0 ≤ (1 - θ) * a₀ + θ * a₁ := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext j; unfold analyticVec; dsimp only
    split_ifs with h0 hj0
    · rfl
    · exact hj0.symm
    · have ha_eq : (1 - (θ : ℂ)) * (a₀ : ℂ) + (θ : ℂ) * (a₁ : ℂ) = (((1 - θ) * a₀ + θ * a₁ : ℝ) : ℂ) := by
        push_cast; ring
      have ha_ne : (((1 - θ) * a₀ + θ * a₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      rw [ha_eq, div_self ha_ne, one_mul, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hj0)]
      have hne : (‖u₀ j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hj0)
      field_simp [hne]
  · intro j; unfold analyticVec; dsimp only
    by_cases h0 : (1 - θ) * a₀ + θ * a₁ = 0
    · simp only [h0, ↓reduceIte]; exact differentiable_const _
    · simp only [h0, ↓reduceIte]
      by_cases hj0 : u₀ j = 0
      · simp only [hj0, ↓reduceIte]; exact differentiable_const 0
      · simp only [hj0, ↓reduceIte]
        refine (Complex.differentiable_exp.comp ?_).mul (differentiable_const _)
        exact (((((differentiable_const 1).sub differentiable_id).mul (differentiable_const _)).add
          (differentiable_id.mul (differentiable_const _))).div_const _).mul (differentiable_const _)
  · let term : Fin m → ℝ := fun j => ‖u₀ j‖ + (if (1 - θ) * a₀ + θ * a₁ = 0 then 0 else
      Real.exp ((max a₀ a₁ / ((1 - θ) * a₀ + θ * a₁)) * |Real.log ‖u₀ j‖|))
    have hterm_nn : ∀ j, 0 ≤ term j := fun j => add_nonneg (norm_nonneg _) (by split_ifs <;> positivity)
    refine ⟨∑ j : Fin m, term j, Finset.sum_nonneg fun j _ => hterm_nn j, ?_⟩
    intro z hz j
    have hle : ‖analyticVec a₀ a₁ θ u₀ z j‖ ≤ term j := by
      unfold analyticVec; dsimp only [term]
      split_ifs with h0 hj0
      · linarith
      · simp; positivity
      · have ha_pos : 0 < (1 - θ) * a₀ + θ * a₁ := lt_of_le_of_ne haθ0 (Ne.symm h0)
        have hre : (((1 - z) * (a₀ : ℂ) + z * (a₁ : ℂ)) / (((1 - θ) * a₀ + θ * a₁ : ℝ) : ℂ) *
            (Real.log ‖u₀ j‖ : ℂ)).re =
            (((1 - z.re) * a₀ + z.re * a₁) / ((1 - θ) * a₀ + θ * a₁)) * Real.log ‖u₀ j‖ := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
            Complex.div_ofReal_re]; simp
        have hunit : ‖u₀ j / (‖u₀ j‖ : ℂ)‖ = 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr hj0)]
        rw [norm_mul, Complex.norm_exp, hre, hunit, mul_one]
        have hc_nn : 0 ≤ ((1 - z.re) * a₀ + z.re * a₁) / ((1 - θ) * a₀ + θ * a₁) :=
          div_nonneg (by nlinarith [hz.1, hz.2]) (le_of_lt ha_pos)
        have hc_le : ((1 - z.re) * a₀ + z.re * a₁) / ((1 - θ) * a₀ + θ * a₁) ≤
            max a₀ a₁ / ((1 - θ) * a₀ + θ * a₁) :=
          div_le_div_of_nonneg_right (by nlinarith [hz.1, hz.2, le_max_left a₀ a₁, le_max_right a₀ a₁]) (le_of_lt ha_pos)
        have harg : (((1 - z.re) * a₀ + z.re * a₁) / ((1 - θ) * a₀ + θ * a₁)) * Real.log ‖u₀ j‖ ≤
            (max a₀ a₁ / ((1 - θ) * a₀ + θ * a₁)) * |Real.log ‖u₀ j‖| :=
          le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc_nn)
            (mul_le_mul_of_nonneg_right hc_le (abs_nonneg _))
        linarith [Real.exp_le_exp.mpr harg, norm_nonneg (u₀ j)]
    exact le_trans hle (Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ j))
  · intro z a hza
    have ha0 : 0 ≤ a := by rcases hza with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have hre_a : ((1 - z) * (a₀ : ℂ) + z * (a₁ : ℂ)).re = a := by
      rcases hza with ⟨hre, rfl⟩ | ⟨hre, rfl⟩ <;> simp [hre]
    by_cases h0 : (1 - θ) * a₀ + θ * a₁ = 0
    · have ha_zero : a = 0 := by rcases hza with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> nlinarith
      have hU : analyticVec a₀ a₁ θ u₀ z = u₀ := by ext j; unfold analyticVec; simp [h0]
      rw [ha_zero, hU, ← h0, hu₀]
    · have haθ_pos : 0 < (1 - θ) * a₀ + θ * a₁ := lt_of_le_of_ne haθ0 (Ne.symm h0)
      have hcoord : ∀ j, ‖analyticVec a₀ a₁ θ u₀ z j‖ =
          if u₀ j = 0 then 0 else ‖u₀ j‖ ^ (a / ((1 - θ) * a₀ + θ * a₁)) := by
        intro j; unfold analyticVec; dsimp only; simp only [h0, ↓reduceIte]
        split_ifs with hj0
        · simp
        · have hre : (((1 - z) * (a₀ : ℂ) + z * (a₁ : ℂ)) / (((1 - θ) * a₀ + θ * a₁ : ℝ) : ℂ) *
              (Real.log ‖u₀ j‖ : ℂ)).re = (a / ((1 - θ) * a₀ + θ * a₁)) * Real.log ‖u₀ j‖ := by
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
              Complex.div_ofReal_re, hre_a]
          have hunit : ‖u₀ j / (‖u₀ j‖ : ℂ)‖ = 1 := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
              div_self (norm_ne_zero_iff.mpr hj0)]
          rw [norm_mul, Complex.norm_exp, hre, hunit, mul_one,
            Real.rpow_def_of_pos (norm_pos_iff.mpr hj0), mul_comm]
      by_cases ha_zero : a = 0
      · unfold lpNorm; simp only [ha_zero, ↓reduceIte]
        refine Finset.sup'_le _ _ fun j _ => ?_
        rw [hcoord j, ha_zero, zero_div]; split_ifs <;> simp
      · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
        unfold lpNorm; simp only [ha_zero, ↓reduceIte]
        have hsum_eq : ∑ j : Fin m, μ j * ‖analyticVec a₀ a₁ θ u₀ z j‖ ^ (1 / a) = 1 := by
          have hsum_u₀ : ∑ j : Fin m, μ j * ‖u₀ j‖ ^ (1 / ((1 - θ) * a₀ + θ * a₁)) = 1 := by
            have h1 := hu₀; unfold lpNorm at h1; simp only [h0, ↓reduceIte] at h1
            have h2 := congrArg (fun x : ℝ => x ^ (1 / ((1 - θ) * a₀ + θ * a₁))) h1
            rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ =>
              mul_nonneg (le_of_lt (hμ j)) (Real.rpow_nonneg (norm_nonneg _) _)),
              mul_one_div_cancel h0, Real.rpow_one, Real.one_rpow] at h2
            exact h2
          trans (∑ j : Fin m, μ j * ‖u₀ j‖ ^ (1 / ((1 - θ) * a₀ + θ * a₁)))
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [hcoord j]
            split_ifs with hj0
            · rw [hj0, norm_zero, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
            · rw [← Real.rpow_mul (norm_nonneg _),
                show a / ((1 - θ) * a₀ + θ * a₁) * (1 / a) = 1 / ((1 - θ) * a₀ + θ * a₁) by field_simp [ha_zero, h0]]
          · exact hsum_u₀
        rw [hsum_eq, Real.one_rpow]

/-- Riesz-Thorin Complex Interpolation Theorem (1927/1939). -/
theorem riesz_thorin_interpolation {m n : ℕ} [NeZero m] [NeZero n]
    {μ : Fin m → ℝ} {ν : Fin n → ℝ} (hμ : ∀ j, 0 < μ j) (hν : ∀ k, 0 < ν k)
    (T : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    {α₀ α₁ β₀ β₁ M₀ M₁ θ : ℝ}
    (hα₀0 : 0 ≤ α₀) (_hα₀1 : α₀ ≤ 1) (hα₁0 : 0 ≤ α₁) (_hα₁1 : α₁ ≤ 1)
    (hβ₀0 : 0 ≤ β₀) (hβ₀1 : β₀ ≤ 1) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ ≤ 1)
    (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hT0 : ∀ u, lpNorm ν β₀ (T u) ≤ M₀ * lpNorm μ α₀ u)
    (hT1 : ∀ u, lpNorm ν β₁ (T u) ≤ M₁ * lpNorm μ α₁ u)
    (u : Fin m → ℂ) :
    lpNorm ν ((1 - θ) * β₀ + θ * β₁) (T u) ≤
      M₀ ^ (1 - θ) * M₁ ^ θ * lpNorm μ ((1 - θ) * α₀ + θ * α₁) u := by
  classical
  let αθ : ℝ := (1 - θ) * α₀ + θ * α₁
  let βθ : ℝ := (1 - θ) * β₀ + θ * β₁
  have hαθ0 : 0 ≤ αθ := by dsimp only [αθ]; nlinarith
  have hβθ0 : 0 ≤ βθ := by dsimp only [βθ]; nlinarith
  have hβθ1 : βθ ≤ 1 := by dsimp only [βθ]; nlinarith
  by_cases hθ_eq0 : θ = 0
  · subst hθ_eq0; simpa only [sub_zero, one_mul, zero_mul, add_zero, Real.rpow_one, Real.rpow_zero, mul_one] using hT0 u
  by_cases hθ_eq1 : θ = 1
  · subst hθ_eq1; simpa only [sub_self, zero_mul, one_mul, zero_add, Real.rpow_zero, Real.rpow_one, one_mul] using hT1 u
  have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ_eq0)
  have hθ_lt1 : θ < 1 := lt_of_le_of_ne hθ1 hθ_eq1
  by_cases hu0 : u = 0
  · subst hu0
    change lpNorm ν βθ (T 0) ≤ M₀ ^ (1 - θ) * M₁ ^ θ * lpNorm μ αθ 0
    rw [map_zero, lpNorm_zero ν hβθ0, lpNorm_zero μ hαθ0, mul_zero]
  by_cases hTu0 : T u = 0
  · rw [hTu0, lpNorm_zero ν hβθ0]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hM₀) _) (Real.rpow_nonneg (le_of_lt hM₁) _))
      (lpNorm_nonneg hμ hαθ0 u)
  have hu_pos : 0 < lpNorm μ αθ u :=
    lt_of_le_of_ne (lpNorm_nonneg hμ hαθ0 u) (Ne.symm (mt (lpNorm_eq_zero_iff hμ hαθ0 u).mp hu0))
  let u₀ : Fin m → ℂ := ((1 / lpNorm μ αθ u : ℝ) : ℂ) • u
  have hu₀_norm : lpNorm μ αθ u₀ = 1 := by
    rw [lpNorm_smul hμ hαθ0, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp [ne_of_gt hu_pos]
  have hTu₀_ne : T u₀ ≠ 0 := by
    intro h; rw [map_smul] at h
    exact hTu0 ((smul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr (by positivity)))
  suffices hunit : lpNorm ν βθ (T u₀) ≤ M₀ ^ (1 - θ) * M₁ ^ θ by
    have hTu_eq : T u = ((lpNorm μ αθ u : ℝ) : ℂ) • T u₀ := by
      dsimp only [u₀]; rw [map_smul, smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel (ne_of_gt hu_pos),
        Complex.ofReal_one, one_smul]
    rw [hTu_eq, lpNorm_smul hν hβθ0, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu_pos), mul_comm]
    exact mul_le_mul_of_nonneg_right hunit (le_of_lt hu_pos)
  obtain ⟨v, hv_norm, hv_pair⟩ := lpNorm_dual_attainment hν hβθ0 hβθ1 hTu₀_ne
  let U : ℂ → Fin m → ℂ := analyticVec α₀ α₁ θ u₀
  let V : ℂ → Fin n → ℂ := analyticVec (1 - β₀) (1 - β₁) θ v
  let F : ℂ → ℂ := fun z => ∑ k : Fin n, (ν k : ℂ) * T (U z) k * V z k
  have hv_norm' : lpNorm ν ((1 - θ) * (1 - β₀) + θ * (1 - β₁)) v = 1 := by
    rwa [show (1 - θ) * (1 - β₀) + θ * (1 - β₁) = 1 - βθ by dsimp only [βθ]; ring]
  obtain ⟨hU_theta, hU_diff, ⟨BU, hBU_nn, hBU⟩, hU_bdry⟩ :=
    analyticVec_props hμ hα₀0 hα₁0 hθ_pos hθ_lt1 hu₀_norm
  obtain ⟨hV_theta, hV_diff, ⟨BV, hBV_nn, hBV⟩, hV_bdry⟩ :=
    analyticVec_props hν (sub_nonneg.mpr hβ₀1) (sub_nonneg.mpr hβ₁1) hθ_pos hθ_lt1 hv_norm'
  have hF_theta : ‖F (θ : ℂ)‖ = lpNorm ν βθ (T u₀) := by
    dsimp only [F, U, V]; rw [hU_theta, hV_theta]; exact hv_pair
  have hT_expand : ∀ (z : ℂ) (k : Fin n), T (U z) k = ∑ j : Fin m, T (Pi.single j (1 : ℂ)) k * U z j := by
    intro z k
    have hdecomp : U z = ∑ j : Fin m, U z j • Pi.single j (1 : ℂ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    rw [map_sum]; simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hF_diff : Differentiable ℂ F := by
    have hF_eq : F = fun z => ∑ k : Fin n, (ν k : ℂ) * (∑ j : Fin m, T (Pi.single j 1) k * U z j) * V z k := by
      funext z; dsimp only [F]; exact Finset.sum_congr rfl fun k _ => by rw [hT_expand]
    rw [hF_eq]
    exact Differentiable.fun_sum fun k _ =>
      ((differentiable_const _).mul (Differentiable.fun_sum fun j _ =>
        (differentiable_const _).mul (hU_diff j))).mul (hV_diff k)
  let B : ℝ := ∑ k : Fin n, ν k * (∑ j : Fin m, ‖T (Pi.single j 1) k‖ * BU) * BV
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (le_of_lt (hν k)) (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) hBU_nn)) hBV_nn
  have hF_bdd : ∀ z ∈ closedStrip, ‖F z‖ ≤ B := by
    intro z hz; dsimp only [F, B]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hν k)), hT_expand]
    have hT_le : ‖∑ j : Fin m, T (Pi.single j 1) k * U z j‖ ≤ ∑ j : Fin m, ‖T (Pi.single j 1) k‖ * BU :=
      le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hBU z hz j) (norm_nonneg _))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hT_le (le_of_lt (hν k))) (hBV z hz k) (norm_nonneg _)
      (mul_nonneg (le_of_lt (hν k)) (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) hBU_nn))
  have hF_M0 : ∀ y : ℝ, ‖F (Complex.I * (y : ℂ))‖ ≤ M₀ := by
    intro y; let z : ℂ := Complex.I * (y : ℂ); have hre0 : z.re = 0 := by simp [z]
    calc ‖F z‖ ≤ lpNorm ν β₀ (T (U z)) * lpNorm ν (1 - β₀) (V z) := holder_weighted hν hβ₀0 hβ₀1 (T (U z)) (V z)
      _ ≤ (M₀ * lpNorm μ α₀ (U z)) * 1 :=
          mul_le_mul (hT0 (U z)) (hV_bdry z (1 - β₀) (Or.inl ⟨hre0, rfl⟩))
            (lpNorm_nonneg hν (sub_nonneg.mpr hβ₀1) _) (mul_nonneg (le_of_lt hM₀) (lpNorm_nonneg hμ hα₀0 _))
      _ ≤ (M₀ * 1) * 1 := by
          rw [mul_one, mul_one]; exact mul_le_mul_of_nonneg_left (hU_bdry z α₀ (Or.inl ⟨hre0, rfl⟩)) (le_of_lt hM₀)
      _ = M₀ := by ring
  have hF_M1 : ∀ y : ℝ, ‖F (1 + Complex.I * (y : ℂ))‖ ≤ M₁ := by
    intro y; let z : ℂ := 1 + Complex.I * (y : ℂ); have hre1 : z.re = 1 := by simp [z]
    calc ‖F z‖ ≤ lpNorm ν β₁ (T (U z)) * lpNorm ν (1 - β₁) (V z) := holder_weighted hν hβ₁0 hβ₁1 (T (U z)) (V z)
      _ ≤ (M₁ * lpNorm μ α₁ (U z)) * 1 :=
          mul_le_mul (hT1 (U z)) (hV_bdry z (1 - β₁) (Or.inr ⟨hre1, rfl⟩))
            (lpNorm_nonneg hν (sub_nonneg.mpr hβ₁1) _) (mul_nonneg (le_of_lt hM₁) (lpNorm_nonneg hμ hα₁0 _))
      _ ≤ (M₁ * 1) * 1 := by
          rw [mul_one, mul_one]; exact mul_le_mul_of_nonneg_left (hU_bdry z α₁ (Or.inr ⟨hre1, rfl⟩)) (le_of_lt hM₁)
      _ = M₁ := by ring
  have h3 := hadamard_three_lines hM₀ hM₁ hB_nn hF_diff.continuous.continuousOn
    hF_diff.differentiableOn hF_bdd hF_M0 hF_M1 (z := (θ : ℂ)) ⟨by simp [hθ0], by simp [hθ1]⟩
  simpa only [hF_theta, Complex.ofReal_re] using h3

/-! ## Section 4: Schur's `L^p` Matrix Test & Hausdorff–Young DFT Inequality -/

/-- **Schur's `L^p` Matrix Norm Test**: If every column of `A : Matrix (Fin n) (Fin m) ℂ`
    has `ℓ¹` norm `≤ C` and every row has `ℓ¹` norm `≤ R` (`C, R > 0`), then for EVERY
    `α = 1 / p ∈ [0, 1]`, `‖A u‖_p ≤ C^α * R^(1 - α) * ‖u‖_p`. -/
theorem schur_test_lp {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin n) (Fin m) ℂ) {C R α : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hcol : ∀ j : Fin m, ∑ i : Fin n, ‖A i j‖ ≤ C)
    (hrow : ∀ i : Fin n, ∑ j : Fin m, ‖A i j‖ ≤ R)
    (u : Fin m → ℂ) :
    lpNorm (fun _ => 1) α (A.mulVec u) ≤ C ^ α * R ^ (1 - α) * lpNorm (fun _ => 1) α u := by
  let T : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ) := Matrix.mulVecLin A
  have hT_Linf : ∀ v, lpNorm (fun _ => 1) 0 (T v) ≤ R * lpNorm (fun _ => 1) 0 v := by
    intro v
    unfold lpNorm; simp only [↓reduceIte]
    refine Finset.sup'_le _ _ fun i _ => ?_
    change ‖∑ j : Fin m, A i j * v j‖ ≤ R * Finset.univ.sup' Finset.univ_nonempty (fun j => ‖v j‖)
    calc ‖∑ j : Fin m, A i j * v j‖
        ≤ ∑ j : Fin m, ‖A i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin m, ‖A i j‖ * Finset.univ.sup' Finset.univ_nonempty (fun j => ‖v j‖) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k => ‖v k‖) (Finset.mem_univ j)) (norm_nonneg _)
      _ = (∑ j : Fin m, ‖A i j‖) * Finset.univ.sup' Finset.univ_nonempty (fun j => ‖v j‖) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ R * Finset.univ.sup' Finset.univ_nonempty (fun j => ‖v j‖) :=
          mul_le_mul_of_nonneg_right (hrow i) (lpNorm_nonneg (fun _ => zero_lt_one) le_rfl v |> fun h => by
            unfold lpNorm at h; simp only [↓reduceIte] at h; exact h)
  have hT_L1 : ∀ v, lpNorm (fun _ => 1) 1 (T v) ≤ C * lpNorm (fun _ => 1) 1 v := by
    intro v
    unfold lpNorm; simp only [one_ne_zero, ↓reduceIte, div_one, Real.rpow_one, one_mul]
    calc ∑ i : Fin n, ‖T v i‖
        ≤ ∑ i : Fin n, ∑ j : Fin m, ‖A i j‖ * ‖v j‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          change ‖∑ j : Fin m, A i j * v j‖ ≤ ∑ j : Fin m, ‖A i j‖ * ‖v j‖
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => by rw [norm_mul])
      _ = ∑ j : Fin m, (∑ i : Fin n, ‖A i j‖) * ‖v j‖ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ j : Fin m, C * ‖v j‖ := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hcol j) (norm_nonneg _)
      _ = C * ∑ j : Fin m, ‖v j‖ := (Finset.mul_sum _ _ _).symm
  have hrt := riesz_thorin_interpolation (fun _ => zero_lt_one) (fun _ => zero_lt_one) T
    le_rfl (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    le_rfl (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    hR hC hα0 hα1 hT_Linf hT_L1 u
  simpa only [T, Matrix.mulVecLin_apply, mul_zero, zero_add, mul_one, mul_comm (R ^ (1 - α))] using hrt

/-- Unitary Discrete Fourier Transform `(ℱ u) k = (1 / √N) * ∑ j, exp(-2π i j k / N) * u j`. -/
noncomputable def dftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun k j =>
    ((1 / Real.sqrt N : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (j.1 * k.1 : ℕ) / (N : ℂ))

/-- **Plancherel Isometry for the Unitary DFT**: `∑ k, ‖(ℱ u) k‖² = ∑ j, ‖u j‖²`. -/
theorem dft_plancherel {N : ℕ} [NeZero N] (u : Fin N → ℂ) :
    lpNorm (fun _ => 1) (1 / 2) ((dftMatrix N).mulVec u) = lpNorm (fun _ => 1) (1 / 2) u := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have horth : ∀ j₁ j₂ : Fin N,
      ∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((j₁.1 : ℂ) - (j₂.1 : ℂ)) * (k.1 : ℂ) / (N : ℂ)) =
        if j₁ = j₂ then (N : ℂ) else 0 := by
    intro j₁ j₂
    by_cases heq : j₁ = j₂
    · subst heq
      simp only [↓reduceIte, sub_self, mul_zero, zero_mul, zero_div, Complex.exp_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    · simp only [heq, ↓reduceIte]
      let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((j₁.1 : ℂ) - (j₂.1 : ℂ)) / (N : ℂ))
      have hpow : ∀ k : Fin N,
          Complex.exp (2 * Real.pi * Complex.I * ((j₁.1 : ℂ) - (j₂.1 : ℂ)) * (k.1 : ℂ) / (N : ℂ)) = ζ ^ k.1 := by
        intro k
        dsimp only [ζ]
        rw [← Complex.exp_nat_mul]
        congr 1; ring
      have hζN : ζ ^ N = 1 := by
        dsimp only [ζ]
        rw [← Complex.exp_nat_mul]
        have harg : (N : ℂ) * (2 * Real.pi * Complex.I * ((j₁.1 : ℂ) - (j₂.1 : ℂ)) / (N : ℂ)) =
            (((j₁.1 : ℤ) - (j₂.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hN_ne]
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I ((j₁.1 : ℤ) - (j₂.1 : ℤ))
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨m, hm⟩ := h1
        have hdiv : ((j₁.1 : ℂ) - (j₂.1 : ℂ)) / (N : ℂ) = (m : ℂ) := by
          have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hm' : (((j₁.1 : ℂ) - (j₂.1 : ℂ)) / (N : ℂ)) * (2 * Real.pi * Complex.I) =
              (m : ℂ) * (2 * Real.pi * Complex.I) := by
            calc (((j₁.1 : ℂ) - (j₂.1 : ℂ)) / (N : ℂ)) * (2 * Real.pi * Complex.I)
                = 2 * Real.pi * Complex.I * ((j₁.1 : ℂ) - (j₂.1 : ℂ)) / (N : ℂ) := by ring
              _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          exact mul_right_cancel₀ h2piI hm'
        have hdiff_eq : (j₁.1 : ℤ) - (j₂.1 : ℤ) = m * (N : ℤ) := by
          have hC : ((j₁.1 : ℤ) - (j₂.1 : ℤ) : ℂ) = ((m * (N : ℤ) : ℤ) : ℂ) := by
            push_cast
            have := congrArg (fun x => x * (N : ℂ)) hdiv
            simpa [div_mul_cancel₀ _ hN_ne] using this
          exact_mod_cast hC
        have hbound : -((N : ℤ)) < (j₁.1 : ℤ) - (j₂.1 : ℤ) ∧ (j₁.1 : ℤ) - (j₂.1 : ℤ) < (N : ℤ) := by
          have h1' : (j₁.1 : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr j₁.2
          have h2' : (j₂.1 : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr j₂.2
          omega
        have hm0 : m = 0 := by nlinarith
        rw [hm0, zero_mul] at hdiff_eq
        have hEqNat : j₁.1 = j₂.1 := by omega
        exact heq (Fin.ext hEqNat)
      simp_rw [hpow]
      rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) N]
      have hgeom := geom_sum_mul ζ N
      rw [hζN, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)
  have hsq_eq : ∑ k : Fin N, ‖(dftMatrix N).mulVec u k‖ ^ 2 = ∑ j : Fin N, ‖u j‖ ^ 2 := by
    have hC : ((∑ k : Fin N, ‖(dftMatrix N).mulVec u k‖ ^ 2 : ℝ) : ℂ) =
        ((∑ j : Fin N, ‖u j‖ ^ 2 : ℝ) : ℂ) := by
      have hnormSq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_sum, Complex.ofReal_sum]
      simp_rw [hnormSq]
      have hexp_lhs : ∑ k : Fin N, (dftMatrix N).mulVec u k * starRingEnd ℂ ((dftMatrix N).mulVec u k) =
          (1 / (N : ℂ)) * ∑ j₁ : Fin N, ∑ j₂ : Fin N, u j₁ * starRingEnd ℂ (u j₂) *
            ∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((j₂.1 : ℂ) - (j₁.1 : ℂ)) * (k.1 : ℂ) / (N : ℂ)) := by
        have hsqrt2 : ((1 / Real.sqrt N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ) = 1 / (N : ℂ) := by
          rw [← Complex.ofReal_mul]
          have : (1 / Real.sqrt N) * (1 / Real.sqrt N) = 1 / (N : ℝ) := by
            rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hN_pos)]
          rw [this]; push_cast; rfl
        have hterm : ∀ k : Fin N,
            (dftMatrix N).mulVec u k * starRingEnd ℂ ((dftMatrix N).mulVec u k) =
            (1 / (N : ℂ)) * ∑ j₁ : Fin N, ∑ j₂ : Fin N, u j₁ * starRingEnd ℂ (u j₂) *
              Complex.exp (2 * Real.pi * Complex.I * ((j₂.1 : ℂ) - (j₁.1 : ℂ)) * (k.1 : ℂ) / (N : ℂ)) := by
          intro k
          simp only [Matrix.mulVec, dotProduct]
          rw [map_sum, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
          simp only [dftMatrix, Matrix.of_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
          have hconj_arg : starRingEnd ℂ (-2 * ↑Real.pi * Complex.I * ↑(j₂.1 * k.1) / ↑N) =
              2 * ↑Real.pi * Complex.I * ↑(j₂.1 * k.1) / ↑N := by
            simp [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          rw [hconj_arg]
          calc ((1 / Real.sqrt N : ℝ) : ℂ) * Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(j₁.1 * k.1) / ↑N) * u j₁ *
                (((1 / Real.sqrt N : ℝ) : ℂ) * Complex.exp (2 * ↑Real.pi * Complex.I * ↑(j₂.1 * k.1) / ↑N) *
                  starRingEnd ℂ (u j₂))
              = (((1 / Real.sqrt N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ)) * (u j₁ * starRingEnd ℂ (u j₂)) *
                (Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(j₁.1 * k.1) / ↑N) *
                  Complex.exp (2 * ↑Real.pi * Complex.I * ↑(j₂.1 * k.1) / ↑N)) := by ring
            _ = (1 / (N : ℂ)) * (u j₁ * starRingEnd ℂ (u j₂) *
                Complex.exp (2 * ↑Real.pi * Complex.I * ((j₂.1 : ℂ) - (j₁.1 : ℂ)) * (k.1 : ℂ) / ↑N)) := by
                rw [hsqrt2, ← Complex.exp_add, mul_assoc]
                congr 2; congr 1
                push_cast; ring
        simp_rw [hterm]
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₂ _ => (Finset.mul_sum _ _ _).symm
      rw [hexp_lhs]
      simp_rw [horth]
      have hdiag : ∑ j₁ : Fin N, ∑ j₂ : Fin N, u j₁ * starRingEnd ℂ (u j₂) * (if j₂ = j₁ then (N : ℂ) else 0) =
          (N : ℂ) * ∑ j₁ : Fin N, u j₁ * starRingEnd ℂ (u j₁) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.sum_eq_single j₁]
        · simp; ring
        · intro j₂ _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ j₁)).elim
      rw [hdiag, ← mul_assoc, one_div_mul_cancel hN_ne, one_mul]
    exact_mod_cast hC
  unfold lpNorm
  simp only [show (1 / 2 : ℝ) ≠ 0 by norm_num, ↓reduceIte, one_mul,
    show (1 : ℝ) / (1 / 2) = 2 by norm_num, Real.rpow_two]
  rw [hsq_eq]

/-- **Hausdorff–Young Inequality for the Unitary DFT (`1 ≤ p ≤ 2`)**:
    For every `α = 1 / p ∈ [1 / 2, 1]`,
    `‖ℱ u‖_{p'} ≤ N^(1/2 - α) * ‖u‖_p` (where `1 / p' = 1 - α`). -/
theorem hausdorff_young_dft {N : ℕ} [NeZero N] {α : ℝ} (hα_lo : 1 / 2 ≤ α) (hα_hi : α ≤ 1)
    (u : Fin N → ℂ) :
    lpNorm (fun _ => 1) (1 - α) ((dftMatrix N).mulVec u) ≤
      (N : ℝ) ^ ((1 / 2 : ℝ) - α) * lpNorm (fun _ => 1) α u := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let T : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) := Matrix.mulVecLin (dftMatrix N)
  have hT_L2 : ∀ v, lpNorm (fun _ => 1) (1 / 2) (T v) ≤ 1 * lpNorm (fun _ => 1) (1 / 2) v := by
    intro v; rw [one_mul]; exact le_of_eq (dft_plancherel v)
  have hT_L1_Linf : ∀ v, lpNorm (fun _ => 1) 0 (T v) ≤ (1 / Real.sqrt N) * lpNorm (fun _ => 1) 1 v := by
    intro v
    unfold lpNorm; simp only [↓reduceIte, one_ne_zero, div_one, Real.rpow_one, one_mul]
    refine Finset.sup'_le _ _ fun k _ => ?_
    change ‖∑ j : Fin N, dftMatrix N k j * v j‖ ≤ (1 / Real.sqrt N) * ∑ j : Fin N, ‖v j‖
    rw [Finset.mul_sum]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    have hnorm_entry : ‖dftMatrix N k j‖ = 1 / Real.sqrt N := by
      simp only [dftMatrix, Matrix.of_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt N), Complex.norm_exp]
      have hre0 : (-2 * ↑Real.pi * Complex.I * ↑(j.1 * k.1) / (N : ℂ)).re = 0 := by
        rw [show (N : ℂ) = ((N : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
        simp [mul_assoc]
      rw [hre0, Real.exp_zero, mul_one]
    rw [hnorm_entry]
  let θ : ℝ := 2 * α - 1
  have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp only [θ]; linarith
  have hrt := riesz_thorin_interpolation (fun _ => zero_lt_one) (fun _ => zero_lt_one) T
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    le_rfl (by norm_num : (0 : ℝ) ≤ 1)
    zero_lt_one (by positivity : 0 < 1 / Real.sqrt N) hθ0 hθ1 hT_L2 hT_L1_Linf u
  have hα_eq : (1 - θ) * (1 / 2) + θ * 1 = α := by dsimp only [θ]; ring
  have hβ_eq : (1 - θ) * (1 / 2) + θ * 0 = 1 - α := by dsimp only [θ]; ring
  have hM_eq : (1 : ℝ) ^ (1 - θ) * (1 / Real.sqrt N) ^ θ = (N : ℝ) ^ ((1 / 2 : ℝ) - α) := by
    rw [Real.one_rpow, one_mul, one_div, Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (le_of_lt hN_pos), ← Real.rpow_neg (le_of_lt hN_pos)]
    congr 1; dsimp only [θ]; ring
  rw [hα_eq, hβ_eq, hM_eq] at hrt
  exact hrt

end RieszThorinHadamard
