import Mathlib.Tactic

/-!
# Pollard Kangaroo Optimal Mean Step, Walk Confluence, and Interval Scaling Laws (D-04)

Original Lean 4 + Mathlib formalization of the exact optimization, confluence,
and variance identities governing tame/wild Pollard kangaroo walks on an interval:

1. `general_am_gm_step`: for any `a, b, m > 0`, `a / m + b * m ≥ 2 * Real.sqrt (a * b)`
   with exact equality iff `m = Real.sqrt (a / b)`.
2. `kangaroo_optimal_mean_step`: specializing `a = N / 2`, `b = 2` yields Pollard's
   classic optimal cost `N / (2 * m) + 2 * m ≥ 2 * Real.sqrt N`, uniquely achieved
   at `m = Real.sqrt N / 2`.
3. `kangaroo_confluence_forever`: if tame and wild walks share a deterministic
   position-indexed step function `step : G → G` and coincide at `k`, then they
   coincide for all `t ≥ 0` steps thereafter.
4. `kangaroo_displacement_match`: if `tame = (b + d1) • P`, `wild = (x + d2) • P`,
   and `tame = wild`, then `(addOrderOf P : ℤ) ∣ ((b - x) + (d1 - d2))`.
5. `kangaroo_power_two_table_sum`: for `k` power-of-two jumps `1, 2, ..., 2^(k-1)`,
   their exact sum is `2 ^ k - 1`.
6. `kangaroo_uniform_step_min_variance`: for any list/function of `r` jump sizes
   `s : Fin r → ℝ`, `r * (∑ i, s i ^ 2) ≥ (∑ i, s i) ^ 2` (Cauchy-Schwarz).
-/

namespace KangarooStepMean

/-- **1. General AM-GM step-size optimization**: `a/m + b*m ≥ 2√(ab)`. -/
theorem general_am_gm_step {a b m : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) :
    2 * Real.sqrt (a * b) ≤ a / m + b * m ∧
      (a / m + b * m = 2 * Real.sqrt (a * b) ↔ m = Real.sqrt (a / b)) := by
  have hsq_ab : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (by positivity)
  have hdiff : a / m + b * m - 2 * Real.sqrt (a * b) =
      (b * m - Real.sqrt (a * b)) ^ 2 / (b * m) := by
    field_simp [ne_of_gt hb, ne_of_gt hm]
    linarith [hsq_ab]
  constructor
  · have hnn : 0 ≤ (b * m - Real.sqrt (a * b)) ^ 2 / (b * m) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith
  · constructor
    · intro heq
      have hz : (b * m - Real.sqrt (a * b)) ^ 2 / (b * m) = 0 := by linarith
      have h0 : (b * m - Real.sqrt (a * b)) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hz).resolve_right (by positivity)
      have hbm : b * m = Real.sqrt (a * b) := sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
      have hsqrt_div : Real.sqrt (a / b) = Real.sqrt (a * b) / b := by
        rw [show a / b = (a * b) / b ^ 2 by field_simp [ne_of_gt hb]]
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hb)]
      rw [hsqrt_div]
      field_simp [ne_of_gt hb]
      linarith
    · intro heq
      have hbm : b * m = Real.sqrt (a * b) := by
        rw [heq]
        have hsqrt_div : Real.sqrt (a / b) = Real.sqrt (a * b) / b := by
          rw [show a / b = (a * b) / b ^ 2 by field_simp [ne_of_gt hb]]
          rw [Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hb)]
        rw [hsqrt_div]
        field_simp [ne_of_gt hb]
      have hz : (b * m - Real.sqrt (a * b)) ^ 2 / (b * m) = 0 := by rw [hbm, sub_self]; simp
      linarith

/-- **2. Classic Pollard kangaroo optimal cost** `N/(2m) + 2m ≥ 2√N` iff `m = √N/2`. -/
theorem kangaroo_optimal_mean_step {N m : ℝ} (hN : 0 < N) (hm : 0 < m) :
    2 * Real.sqrt N ≤ N / (2 * m) + 2 * m ∧
      (N / (2 * m) + 2 * m = 2 * Real.sqrt N ↔ m = Real.sqrt N / 2) := by
  have h := general_am_gm_step (by linarith : 0 < N / 2) (by norm_num : (0 : ℝ) < 2) hm
  have hab : (N / 2) * 2 = N := by ring
  have hdiv1 : (N / 2) / m = N / (2 * m) := by ring
  have hdiv2 : Real.sqrt ((N / 2) / 2) = Real.sqrt N / 2 := by
    rw [show (N / 2) / 2 = N / 4 by ring, Real.sqrt_div (le_of_lt hN)]
    norm_num
  simpa [hab, hdiv1, hdiv2] using h

/-- **3. Deterministic walk confluence**: meeting once implies matching forever. -/
theorem kangaroo_confluence_forever {G : Type*} (step : G → G) {x y : G}
    (hmeet : x = y) (t : ℕ) :
    step^[t] x = step^[t] y := by
  rw [hmeet]

/-- **4. Exact tame-wild discrete-log recovery** modulo `addOrderOf P`. -/
theorem kangaroo_displacement_match {G : Type*} [AddCommGroup G]
    {P tame wild : G} {b x d1 d2 : ℤ}
    (ht : tame = (b + d1) • P) (hw : wild = (x + d2) • P) (hcol : tame = wild) :
    (addOrderOf P : ℤ) ∣ ((b - x) + (d1 - d2)) := by
  apply addOrderOf_dvd_iff_zsmul_eq_zero.mpr
  have : ((b - x) + (d1 - d2)) • P = ((b + d1) - (x + d2)) • P := by congr 1; ring
  rw [this, sub_smul, ← ht, ← hw, hcol, sub_self]

/-- **5. Power-of-two jump-table sum**: `∑_{i < k} 2^i = 2^k - 1`. -/
theorem kangaroo_power_two_table_sum (k : ℕ) :
    ∑ i ∈ Finset.range k, 2 ^ i = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    omega

/-- **6. Cauchy-Schwarz jump-size variance floor**: `(∑ s_i)^2 ≤ r * ∑ s_i^2`. -/
theorem kangaroo_uniform_step_min_variance {r : ℕ} (s : Fin r → ℝ) :
    (∑ i : Fin r, s i) ^ 2 ≤ (r : ℝ) * ∑ i : Fin r, s i ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin r, ∑ j : Fin r, (s i - s j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i : Fin r, ∑ j : Fin r, (s i - s j) ^ 2 =
      2 * ((r : ℝ) * ∑ i : Fin r, s i ^ 2 - (∑ i : Fin r, s i) ^ 2) := by
    have h1 : ∀ i : Fin r, ∑ j : Fin r, (s i - s j) ^ 2 =
        (r : ℝ) * s i ^ 2 - (2 * s i) * (∑ j : Fin r, s j) + ∑ j : Fin r, s j ^ 2 := by
      intro i
      have : ∀ j : Fin r, (s i - s j) ^ 2 = s i ^ 2 - (2 * s i) * s j + s j ^ 2 := fun j => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

end KangarooStepMean
