import Mathlib

namespace ECDLP.R2LPS4

/-- Exact cubic identity underlying the 2-LP S_4 pair-table cost barrier. -/
theorem cubic_identity {R : Type*} [CommRing R] (K r : R) :
    4 * (K ^ 3 + r) ^ 3 - 27 * r ^ 2 * K ^ 3 =
      (2 * K ^ 3 - r) ^ 2 * (K ^ 3 + 4 * r) := by
  ring

/-- For positive `K, r`, the pair-table cost `W = K^2 + r/K` obeys
`4 (K^2 + r/K)^3 >= 27 r^2`. -/
theorem pair_table_cube_ineq (K r : ℝ) (hK : 0 < K) (hr : 0 < r) :
    27 * r ^ 2 ≤ 4 * (K ^ 2 + r / K) ^ 3 := by
  have hKne : K ≠ 0 := ne_of_gt hK
  have hK3 : 0 < K ^ 3 := pow_pos hK 3
  have hnonneg : 0 ≤ (2 * K ^ 3 - r) ^ 2 * (K ^ 3 + 4 * r) := by
    apply mul_nonneg (sq_nonneg _)
    nlinarith
  have h1 : 0 ≤ 4 * (K ^ 3 + r) ^ 3 - 27 * r ^ 2 * K ^ 3 := by
    rw [cubic_identity]
    exact hnonneg
  have h2 : 27 * r ^ 2 * K ^ 3 ≤ 4 * (K ^ 3 + r) ^ 3 := by linarith
  have hdiv : 27 * r ^ 2 * K ^ 3 / K ^ 3 ≤ 4 * (K ^ 3 + r) ^ 3 / K ^ 3 :=
    div_le_div_of_nonneg_right h2 (le_of_lt hK3)
  have hleft : 27 * r ^ 2 * K ^ 3 / K ^ 3 = 27 * r ^ 2 := by
    field_simp [hKne]
  have hright : 4 * (K ^ 3 + r) ^ 3 / K ^ 3 = 4 * (K ^ 2 + r / K) ^ 3 := by
    field_simp [hKne]
  linarith

/-- Conditional 2-LP pair-table lower bound:
if total work `W` is at least the normalized pair-table cost
`K^2 + r/K`, then `W >= (27/4)^(1/3) * r^(2/3)`. -/
theorem conditional_bound (K r W : ℝ) (hK : 0 < K) (hr : 0 < r)
    (hW : K ^ 2 + r / K ≤ W) :
    (27 / 4 : ℝ) ^ (1 / 3 : ℝ) * r ^ (2 / 3 : ℝ) ≤ W := by
  have hcube : 27 * r ^ 2 ≤ 4 * (K ^ 2 + r / K) ^ 3 :=
    pair_table_cube_ineq K r hK hr
  set B : ℝ := (27 / 4 : ℝ) ^ (1 / 3 : ℝ) * r ^ (2 / 3 : ℝ)
  have h27 : (0 : ℝ) ≤ 27 / 4 := by norm_num
  have hB_nonneg : 0 ≤ B := by
    apply mul_nonneg (Real.rpow_nonneg h27 _) (Real.rpow_nonneg (le_of_lt hr) _)
  have hW_pos : 0 < W := by
    have hK2 : 0 < K ^ 2 := pow_pos hK 2
    have hrK : 0 < r / K := div_pos hr hK
    linarith
  have hB3 : B ^ 3 = (27 / 4) * r ^ 2 := by
    have hc3 : ((27 / 4 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 27 / 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h27]
      norm_num
    have hr3 : (r ^ (2 / 3 : ℝ)) ^ 3 = r ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr)]
      norm_num
    simp only [B, mul_pow, hc3, hr3]
  have hW3 : B ^ 3 ≤ W ^ 3 := by
    have hW3' : (K ^ 2 + r / K) ^ 3 ≤ W ^ 3 :=
      pow_le_pow_left₀ (by positivity : 0 ≤ K ^ 2 + r / K) hW 3
    nlinarith
  by_contra hlt
  have hWB : W < B := lt_of_not_ge hlt
  have hdiff : 0 < B ^ 3 - W ^ 3 := by
    have hfac : B ^ 3 - W ^ 3 = (B - W) * (B ^ 2 + B * W + W ^ 2) := by ring
    rw [hfac]
    have hsum : 0 < B ^ 2 + B * W + W ^ 2 := by
      have hBpos : 0 < B := lt_trans hW_pos hWB
      have hBW : 0 < B * W := mul_pos hBpos hW_pos
      nlinarith [sq_nonneg B, sq_nonneg W]
    exact mul_pos (sub_pos.mpr hWB) hsum
  linarith

/-- At the equality schedule `K^3 = r/2`, the pair-table cost is exactly
`3 K^2` and its cube is `(27/4) r^2`, meeting the cube inequality. -/
theorem equality_schedule (K r : ℝ) (hK : 0 < K) (hK3 : K ^ 3 = r / 2) :
    K ^ 2 + r / K = 3 * K ^ 2 ∧
      (K ^ 2 + r / K) ^ 3 = (27 / 4) * r ^ 2 := by
  have hKne : K ≠ 0 := ne_of_gt hK
  have hr : r = 2 * K ^ 3 := by linarith
  constructor
  · rw [hr]
    field_simp [hKne]
    ring
  · rw [hr]
    field_simp [hKne]
    ring

/-- `ECDLP.R2LPS4.main`: exact cubic identity, positive pair-table inequality,
conditional lower bound, and equality schedule for the normalized 2-LP
pair-table model (uniform-hit probes, M >= K partial relations). -/
theorem main (K r W : ℝ) (hK : 0 < K) (hr : 0 < r)
    (hW : K ^ 2 + r / K ≤ W) :
    4 * (K ^ 3 + r) ^ 3 - 27 * r ^ 2 * K ^ 3 =
        (2 * K ^ 3 - r) ^ 2 * (K ^ 3 + 4 * r) ∧
      27 * r ^ 2 ≤ 4 * (K ^ 2 + r / K) ^ 3 ∧
      (27 / 4 : ℝ) ^ (1 / 3 : ℝ) * r ^ (2 / 3 : ℝ) ≤ W ∧
      (K ^ 3 = r / 2 →
        K ^ 2 + r / K = 3 * K ^ 2 ∧
          (K ^ 2 + r / K) ^ 3 = (27 / 4) * r ^ 2) := by
  refine ⟨cubic_identity K r, pair_table_cube_ineq K r hK hr,
    conditional_bound K r W hK hr hW, ?_⟩
  intro hK3
  exact equality_schedule K r hK hK3

end ECDLP.R2LPS4
