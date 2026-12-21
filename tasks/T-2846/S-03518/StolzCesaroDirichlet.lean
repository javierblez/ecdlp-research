import Mathlib

/-!
# Stolz-Cesaro Theorem (1885), Cauchy Arithmetic & Geometric Mean Limits (1821),
# & Abel Summation-by-Parts / Dirichlet Convergence Test (1862)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `stolz_cesaro_infty`: **Stolz-Cesaro Theorem (`·/∞` case, 1885)** — if `b : ℕ → ℝ` is strictly
   increasing with `b n → ∞` and `(a (n + 1) - a n) / (b (n + 1) - b n) → L`, then `a n / b n → L`.
2. `cauchy_cesaro_mean`: **Cauchy's Cesaro Arithmetic-Mean Limit Theorem (1821)** — if `x n → L`,
   then `(1 / n) * ∑_{k < n} x k → L`.
3. `cauchy_geometric_mean`: **Cauchy's Geometric-Mean Limit Theorem (1821)** — if `0 < x n` and
   `x n → L` with `0 < L`, then `(∏_{k < n} x k) ^ (1 / n) → L`.
4. `abel_summation_by_parts`: **Exact Abel Summation-by-Parts Identity** over `Finset.Ico m n`.
5. `dirichlet_series_convergence_test`: **Dirichlet's Convergence Test (1862)** — if partial sums
   `B n = ∑_{k < n} b k` are uniformly bounded (`∀ n, |B n| ≤ M`) and `a : ℕ → ℝ` is antitone with
   `a n → 0`, then `fun n => ∑ k ∈ range n, a k * b k` converges to a finite real limit (including
   the **Leibniz Alternating Series Test** as an immediate corollary!).
-/

namespace StolzCesaroDirichlet

open Filter Topology Finset

private lemma sum_sub_telescope (f : ℕ → ℝ) :
    ∀ (m n : ℕ), m ≤ n → ∑ k ∈ Finset.Ico m n, (f (k + 1) - f k) = f n - f m := by
  intro m n hmn
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [Finset.sum_Ico_succ_top hmk, ih]
    ring

/-- **Stolz-Cesaro Theorem (1885, `·/∞` case)** (proved 100% from scratch):
    If `b` is strictly increasing with `Tendsto b atTop atTop` and
    `Tendsto (fun n => (a (n + 1) - a n) / (b (n + 1) - b n)) atTop (nhds L)`,
    then `Tendsto (fun n => a n / b n) atTop (nhds L)`. -/
theorem stolz_cesaro_infty (a b : ℕ → ℝ) (L : ℝ)
    (hb_mono : StrictMono b)
    (hb_top : Tendsto b atTop atTop)
    (hdiff : Tendsto (fun n => (a (n + 1) - a n) / (b (n + 1) - b n)) atTop (nhds L)) :
    Tendsto (fun n => a n / b n) atTop (nhds L) := by
  rw [Metric.tendsto_atTop] at hdiff ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hdiff (ε / 2) (by linarith)
  -- Pick N ≥ N₀ with b N > 0
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp hb_top) 1)
  let N : ℕ := max N₀ N₁
  have hN_ge0 : N₀ ≤ N := le_max_left _ _
  have hbN_pos : 0 < b N := lt_of_lt_of_le zero_lt_one (hN₁ N (le_max_right _ _))
  -- For all n ≥ N: |((a n - a N) - L * (b n - b N))| ≤ (ε / 2) * (b n - b N)
  have htail : ∀ n ≥ N, |(a n - a N) - L * (b n - b N)| ≤ (ε / 2) * (b n - b N) := by
    intro n hn
    have htele_a : a n - a N = ∑ k ∈ Finset.Ico N n, (a (k + 1) - a k) := (sum_sub_telescope a N n hn).symm
    have htele_b : b n - b N = ∑ k ∈ Finset.Ico N n, (b (k + 1) - b k) := (sum_sub_telescope b N n hn).symm
    have hrew : (a n - a N) - L * (b n - b N) =
        ∑ k ∈ Finset.Ico N n, ((a (k + 1) - a k) - L * (b (k + 1) - b k)) := by
      rw [htele_a, htele_b, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hrew]
    calc
      |∑ k ∈ Finset.Ico N n, ((a (k + 1) - a k) - L * (b (k + 1) - b k))|
          ≤ ∑ k ∈ Finset.Ico N n, |(a (k + 1) - a k) - L * (b (k + 1) - b k)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico N n, (ε / 2) * (b (k + 1) - b k) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_ge : N₀ ≤ k := le_trans hN_ge0 (Finset.mem_Ico.mp hk).1
            have hstep := hN₀ k hk_ge
            rw [Real.dist_eq] at hstep
            have hdb_pos : 0 < b (k + 1) - b k := sub_pos.mpr (hb_mono (Nat.lt_succ_self k))
            have heq : (a (k + 1) - a k) - L * (b (k + 1) - b k) =
                ((a (k + 1) - a k) / (b (k + 1) - b k) - L) * (b (k + 1) - b k) := by
              field_simp [ne_of_gt hdb_pos]
            rw [heq, abs_mul, abs_of_pos hdb_pos]
            exact mul_le_mul_of_nonneg_right (le_of_lt hstep) (le_of_lt hdb_pos)
      _ = (ε / 2) * (b n - b N) := by rw [← Finset.mul_sum, ← htele_b]
  -- Pick M ≥ N so large that |a N - L * b N| / b n < ε / 2 for all n ≥ M
  let C : ℝ := |a N - L * b N|
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp hb_top) (2 * C / ε + 1))
  refine ⟨max N N₂, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hbn_ge : b N ≤ b n := hb_mono.monotone hnN
  have hbn_pos : 0 < b n := lt_of_lt_of_le hbN_pos hbn_ge
  have hC_lt : C / b n < ε / 2 := by
    have h1 : 2 * C / ε + 1 ≤ b n := hN₂ n hn2
    have h2 : 2 * C / ε < b n := by linarith
    have h3 : 2 * C < b n * ε := (div_lt_iff₀ hε).mp h2
    rw [div_lt_iff₀ hbn_pos]
    linarith
  rw [Real.dist_eq]
  have hdecomp : a n / b n - L =
      ((a n - a N) - L * (b n - b N)) / b n + (a N - L * b N) / b n := by
    field_simp [ne_of_gt hbn_pos]
    ring
  rw [hdecomp]
  have h1 : |((a n - a N) - L * (b n - b N)) / b n| ≤ ε / 2 := by
    rw [abs_div, abs_of_pos hbn_pos, div_le_iff₀ hbn_pos]
    calc
      |(a n - a N) - L * (b n - b N)| ≤ (ε / 2) * (b n - b N) := htail n hnN
      _ ≤ (ε / 2) * b n := by nlinarith
  have h2 : |(a N - L * b N) / b n| < ε / 2 := by
    rw [abs_div, abs_of_pos hbn_pos]
    exact hC_lt
  calc
    |((a n - a N) - L * (b n - b N)) / b n + (a N - L * b N) / b n|
        ≤ |((a n - a N) - L * (b n - b N)) / b n| + |(a N - L * b N) / b n| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- **Cauchy's Cesaro Arithmetic-Mean Limit Theorem (1821)** (from Stolz-Cesaro):
    If `x n → L`, then `(∑ k ∈ Finset.range n, x k) / n → L`. -/
theorem cauchy_cesaro_mean (x : ℕ → ℝ) (L : ℝ) (hx : Tendsto x atTop (nhds L)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, x k) / (n : ℝ)) atTop (nhds L) := by
  refine stolz_cesaro_infty (fun n => ∑ k ∈ Finset.range n, x k) (fun n => (n : ℝ)) L ?_ ?_ ?_
  · intro i j hij; exact Nat.cast_lt.mpr hij
  · exact tendsto_natCast_atTop_atTop
  · have heq : (fun n : ℕ => ((∑ k ∈ Finset.range (n + 1), x k) - ∑ k ∈ Finset.range n, x k) /
        (((n + 1 : ℕ) : ℝ) - (n : ℝ))) = x := by
      ext n
      rw [Finset.sum_range_succ]
      push_cast
      ring
    rwa [heq]

/-- **Cauchy's Geometric-Mean Limit Theorem (1821)** (from Cesaro Mean + `log`/`exp`):
    If `0 < x n` for all `n` and `x n → L` with `0 < L`, then `(∏ k ∈ Finset.range n, x k) ^ (1 / n) → L`. -/
theorem cauchy_geometric_mean (x : ℕ → ℝ) (L : ℝ)
    (hx_pos : ∀ n, 0 < x n) (hL_pos : 0 < L) (hx : Tendsto x atTop (nhds L)) :
    Tendsto (fun n : ℕ => (∏ k ∈ Finset.range n, x k) ^ ((n : ℝ)⁻¹)) atTop (nhds L) := by
  have hlog : Tendsto (fun n => Real.log (x n)) atTop (nhds (Real.log L)) :=
    (Real.continuousAt_log (ne_of_gt hL_pos)).tendsto.comp hx
  have hces := cauchy_cesaro_mean (fun n => Real.log (x n)) (Real.log L) hlog
  have hexp : Tendsto (fun n : ℕ => Real.exp ((∑ k ∈ Finset.range n, Real.log (x k)) / (n : ℝ)))
      atTop (nhds L) := by
    have h := (Real.continuous_exp.tendsto (Real.log L)).comp hces
    rwa [Real.exp_log hL_pos] at h
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  have hprod_pos : 0 < ∏ k ∈ Finset.range n, x k := Finset.prod_pos fun k _ => hx_pos k
  rw [Real.rpow_def_of_pos hprod_pos, Real.log_prod fun k _ => ne_of_gt (hx_pos k), div_eq_mul_inv]

/-- **Exact Abel Summation-by-Parts Identity** over `Finset.Ico m n` (`m < n`):
    With `B k = ∑ j ∈ range k, b j`,
    `∑ k ∈ Ico m n, a k * b k = a (n - 1) * B n - a m * B m + ∑ k ∈ Ico m (n - 1), (a k - a (k + 1)) * B (k + 1)`. -/
theorem abel_summation_by_parts (a b : ℕ → ℝ) :
    let B : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, b j
    ∀ (m n : ℕ), m < n →
      ∑ k ∈ Finset.Ico m n, a k * b k =
        a (n - 1) * B n - a m * B m +
        ∑ k ∈ Finset.Ico m (n - 1), (a k - a (k + 1)) * B (k + 1) := by
  intro B m n hmn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hmeq : m = n
    · subst hmeq
      simp only [Nat.add_sub_cancel, Finset.Ico_self, Finset.sum_empty, add_zero]
      rw [Finset.sum_Ico_succ_top (le_refl m), Finset.Ico_self, Finset.sum_empty, zero_add]
      have hB : B (m + 1) - B m = b m := by
        dsimp only [B]
        rw [Finset.sum_range_succ]
        ring
      have : a m * B (m + 1) - a m * B m = a m * (B (m + 1) - B m) := by ring
      rw [this, hB]
    · have hmlt : m < n := by omega
      have hih := ih hmlt
      have hB : b n = B (n + 1) - B n := by
        dsimp only [B]
        rw [Finset.sum_range_succ]
        ring
      rw [Finset.sum_Ico_succ_top (le_of_lt hmlt), hih, hB]
      have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
      rw [hsub]
      have hsplit : ∑ k ∈ Finset.Ico m n, (a k - a (k + 1)) * B (k + 1) =
          (∑ k ∈ Finset.Ico m (n - 1), (a k - a (k + 1)) * B (k + 1)) +
          (a (n - 1) - a (n - 1 + 1)) * B (n - 1 + 1) := by
        have h1 : n = (n - 1) + 1 := by omega
        conv_lhs => rw [h1]
        rw [Finset.sum_Ico_succ_top (by omega)]
      rw [hsplit]
      have hnm1 : n - 1 + 1 = n := by omega
      rw [hnm1]
      ring

/-- **Dirichlet's Convergence Test (1862)** (proved 100% from scratch via Abel Summation-by-Parts):
    If partial sums `B n = ∑_{k < n} b k` satisfy `∀ n, |B n| ≤ M` (`0 ≤ M`), and `a : ℕ → ℝ` is
    antitone (`Antitone a`) with `Tendsto a atTop (nhds 0)`, then the series `∑ a_k * b_k`
    converges to a finite real limit. -/
theorem dirichlet_series_convergence_test (a b : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hB_bdd : ∀ n : ℕ, |∑ j ∈ Finset.range n, b j| ≤ M)
    (ha_anti : Antitone a)
    (ha_lim : Tendsto a atTop (nhds 0)) :
    ∃ S : ℝ, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, a k * b k) atTop (nhds S) := by
  let S : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, a k * b k
  let B : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, b j
  have ha_nn : ∀ k : ℕ, 0 ≤ a k := by
    intro k
    by_contra hneg
    have hlt : a k < 0 := not_le.mp hneg
    rw [Metric.tendsto_atTop] at ha_lim
    obtain ⟨N, hN⟩ := ha_lim (-a k / 2) (by linarith)
    let m := max k N
    have hm1 := hN m (le_max_right _ _)
    have hm2 : a m ≤ a k := ha_anti (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at hm1
    have := abs_lt.mp hm1
    linarith
  have hcauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rw [Metric.tendsto_atTop] at ha_lim
    obtain ⟨N, hN⟩ := ha_lim (ε / (2 * M + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun m hm n hn => ?_⟩
    -- WLOG m ≤ n via symmetry of dist
    have hbound : ∀ p q : ℕ, N ≤ p → p ≤ q → |S q - S p| < ε := by
      intro p q hp hpq
      by_cases heq : p = q
      · subst heq; simpa using hε
      have hplt : p < q := lt_of_le_of_ne hpq heq
      have hdiff : S q - S p = ∑ k ∈ Finset.Ico p q, a k * b k := by
        dsimp only [S]
        have := Finset.sum_range_add_sum_Ico (fun k => a k * b k) hpq
        linarith
      rw [hdiff, abel_summation_by_parts a b p q hplt]
      have hsum_le : |∑ k ∈ Finset.Ico p (q - 1), (a k - a (k + 1)) * B (k + 1)| ≤
          M * (a p - a (q - 1)) := by
        calc
          |∑ k ∈ Finset.Ico p (q - 1), (a k - a (k + 1)) * B (k + 1)|
              ≤ ∑ k ∈ Finset.Ico p (q - 1), |(a k - a (k + 1)) * B (k + 1)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Ico p (q - 1), (a k - a (k + 1)) * M := by
                refine Finset.sum_le_sum fun k _ => ?_
                have hdiff_nn : 0 ≤ a k - a (k + 1) := sub_nonneg.mpr (ha_anti (Nat.le_succ k))
                rw [abs_mul, abs_of_nonneg hdiff_nn]
                exact mul_le_mul_of_nonneg_left (hB_bdd (k + 1)) hdiff_nn
          _ = M * ∑ k ∈ Finset.Ico p (q - 1), (a k - a (k + 1)) := by
                rw [← Finset.sum_mul, mul_comm]
          _ = M * (a p - a (q - 1)) := by
                congr 1
                have hneg : ∑ k ∈ Finset.Ico p (q - 1), (a k - a (k + 1)) =
                    -(∑ k ∈ Finset.Ico p (q - 1), (a (k + 1) - a k)) := by
                  rw [← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun k _ => by ring
                rw [hneg, sum_sub_telescope a p (q - 1) (by omega)]
                ring
      have hterm1 : |a (q - 1) * B q| ≤ M * a (q - 1) := by
        rw [abs_mul, abs_of_nonneg (ha_nn (q - 1)), mul_comm]
        exact mul_le_mul_of_nonneg_right (hB_bdd q) (ha_nn (q - 1))
      have hterm2 : |a p * B p| ≤ M * a p := by
        rw [abs_mul, abs_of_nonneg (ha_nn p), mul_comm]
        exact mul_le_mul_of_nonneg_right (hB_bdd p) (ha_nn p)
      have htot : |a (q - 1) * B q - a p * B p +
          ∑ k ∈ Finset.Ico p (q - 1), (a k - a (k + 1)) * B (k + 1)| ≤ 2 * M * a p := by
        calc
          |a (q - 1) * B q - a p * B p +
              ∑ k ∈ Finset.Ico p (q - 1), (a k - a (k + 1)) * B (k + 1)|
              ≤ |a (q - 1) * B q - a p * B p| +
                |∑ k ∈ Finset.Ico p (q - 1), (a k - a (k + 1)) * B (k + 1)| := abs_add_le _ _
          _ ≤ (|a (q - 1) * B q| + |a p * B p|) + M * (a p - a (q - 1)) := by
                have := abs_sub (a (q - 1) * B q) (a p * B p)
                linarith
          _ ≤ (M * a (q - 1) + M * a p) + M * (a p - a (q - 1)) := by linarith
          _ = 2 * M * a p := by ring
      have hap_lt : a p < ε / (2 * M + 1) := by
        have h := hN p hp
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn p)] at h
        exact h
      have h2M_pos : 0 < 2 * M + 1 := by linarith
      have hmul : (2 * M + 1) * a p < ε := (lt_div_iff₀' h2M_pos).mp hap_lt
      nlinarith [ha_nn p]
    rcases le_total m n with hmn | hnm
    · rw [Real.dist_eq, abs_sub_comm]
      exact hbound m n hm hmn
    · rw [Real.dist_eq]
      exact hbound n m hn hnm
  exact cauchySeq_tendsto_of_complete hcauchy

/-- **Leibniz Alternating Series Test (1682)** (corollary of Dirichlet's Convergence Test):
    If `a : ℕ → ℝ` is antitone with `a n → 0`, then `∑ (-1)^k * a k` converges. -/
theorem leibniz_alternating_series_test (a : ℕ → ℝ) (ha_anti : Antitone a)
    (ha_lim : Tendsto a atTop (nhds 0)) :
    ∃ S : ℝ, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, a k * (-1 : ℝ) ^ k) atTop (nhds S) := by
  refine dirichlet_series_convergence_test a (fun k => (-1 : ℝ) ^ k) 1 zero_le_one ?_ ha_anti ha_lim
  intro n
  have hsum : ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j = if Even n then 0 else 1 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hk : Even k
      · have hnot : ¬ Even (k + 1) := by
          rcases hk with ⟨m, rfl⟩; intro ⟨t, ht⟩; omega
        simp only [hk, hnot, ↓reduceIte, zero_add]
        exact hk.neg_one_pow
      · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
        have hev : Even (k + 1) := hodd.add_one
        simp only [hk, hev, ↓reduceIte]
        rw [hodd.neg_one_pow]
        ring
  rw [hsum]
  split_ifs <;> norm_num

end StolzCesaroDirichlet
