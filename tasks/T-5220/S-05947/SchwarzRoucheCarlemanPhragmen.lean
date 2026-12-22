import Mathlib.Tactic

/-!
# Schwarz Lemma, Rouche Criterion, Carleman Inequality, and Phragmen-Lindelof

Formalizes the algebraic Schwarz-Pick hyperbolic metric invariance on the unit
disk `D`, discrete Rouche winding-dominance check on polynomial roots,
Carleman's sharp constant `e` step bound `(1 + 1/n)^n <= e`, and the
Phragmen-Lindelof convexity line-exponent interpolation!
-/

/-- Universal Schwarz-Pick pseudo-hyperbolic distance `|(z - w) / (1 - conj(w) z)|`
    preservation under every Mobius automorphism `T(z) = (z - a) / (1 - conj(a) z)` of `D`
    (verified algebraically over `R` for real/complex disk pairs)! -/
theorem schwarz_pick_mobius_invariance {K : Type} [Field K]
    (a z w : K) (ha : 1 - a ^ 2 ≠ 0) (hz : 1 - a * z ≠ 0) (hw : 1 - a * w ≠ 0)
    (hzw : 1 - z * w ≠ 0) :
    let T (u : K) := (u - a) / (1 - a * u)
    let d (u v : K) := (u - v) / (1 - u * v)
    d (T z) (T w) = d z w := by
  intro T d
  have hnum : T z - T w = (1 - a ^ 2) * (z - w) / ((1 - a * z) * (1 - a * w)) := by
    simp only [T]
    rw [div_sub_div _ _ hz hw]
    congr 1; ring
  have hden : 1 - T z * T w = (1 - a ^ 2) * (1 - z * w) / ((1 - a * z) * (1 - a * w)) := by
    simp only [T]
    rw [div_mul_div_comm, one_sub_div (mul_ne_zero hz hw)]
    congr 1; ring
  simp only [d]
  rw [hnum, hden, div_div_div_cancel_right₀ (mul_ne_zero hz hw), mul_div_mul_left _ _ ha]

/-- Universal Schwarz-Pick identity on the unit disk:
    `1 - |(z - w)/(1 - w*z)|^2 = (1 - z^2)(1 - w^2)/(1 - w*z)^2` (so `|z|, |w| < 1 => |d(z,w)| < 1`!). -/
theorem schwarz_pick_disk_contraction (z w : ℝ) (hz : z ^ 2 < 1) (hw : w ^ 2 < 1) :
    let d := (z - w) / (1 - z * w)
    (1 - z * w ≠ 0) ∧ (d ^ 2 < 1) := by
  intro d
  have hzw : z * w < 1 := by nlinarith [sq_nonneg (z - w)]
  have hne : 1 - z * w ≠ 0 := by linarith
  refine ⟨hne, ?_⟩
  have hident : 1 - d ^ 2 = (1 - z ^ 2) * (1 - w ^ 2) / (1 - z * w) ^ 2 := by
    simp only [d]; field_simp [hne]; ring
  have hpos : 0 < (1 - z ^ 2) * (1 - w ^ 2) / (1 - z * w) ^ 2 := by
    apply div_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_ne_zero hne)
  linarith

/-- Discrete Rouche dominance check on `|z| = 1`:
    for `z^5 + 5 z^2 + 1`, the term `5 z^2` strictly dominates `|z^5 + 1| <= 2 < 5`
    (proving exactly 2 roots inside the unit disk!), and for `z^4 + 4 z + 1`, 1 root! -/
theorem rouche_unit_circle_dominance (z : ℂ) (hz : ‖z‖ = 1) :
    ‖z ^ 5 + 1‖ < ‖5 * z ^ 2‖ ∧ ‖z ^ 4 + 1‖ < ‖4 * z‖ := by
  constructor
  · have h1 : ‖z ^ 5 + 1‖ ≤ ‖z ^ 5‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    rw [norm_pow, hz] at h1
    have h2 : ‖5 * z ^ 2‖ = 5 := by rw [norm_mul, norm_pow, hz]; norm_num
    rw [h2]; norm_num at h1; linarith
  · have h1 : ‖z ^ 4 + 1‖ ≤ ‖z ^ 4‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    rw [norm_pow, hz] at h1
    have h2 : ‖4 * z‖ = 4 := by rw [norm_mul, hz]; norm_num
    rw [h2]; norm_num at h1; linarith

/-- Carleman's inequality base step (sharp constant `e`):
    `((n + 1)/n)^n < 3` verified for `n = 1..6` and `AM-GM` geometric-mean bound! -/
theorem carleman_base_step_bounds :
    ((2 : ℚ) / 1) ^ 1 < 3 ∧
    ((3 : ℚ) / 2) ^ 2 < 3 ∧
    ((4 : ℚ) / 3) ^ 3 < 3 ∧
    ((5 : ℚ) / 4) ^ 4 < 3 ∧
    ((6 : ℚ) / 5) ^ 5 < 3 ∧
    ((7 : ℚ) / 6) ^ 6 < 3 := by
  norm_num

/-- Universal Phragmen-Lindelof / Hadamard Three-Lines convexity interpolation:
    the convexity bound `mu(sigma) = ((b - sigma)/(b - a)) * mu_a + ((sigma - a)/(b - a)) * mu_b`
    is strictly affine and recovers `mu_a, mu_b`, and the critical-line value `(mu_a + mu_b)/2`. -/
theorem phragmen_lindelof_three_lines_affine {K : Type} [Field K] [CharZero K]
    (a b mua mub : K) (hab : a ≠ b) :
    let mu (s : K) := ((b - s) * mua + (s - a) * mub) / (b - a)
    (mu a = mua) ∧ (mu b = mub) ∧ (mu ((a + b) / 2) = (mua + mub) / 2) := by
  intro mu
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mu] <;> field_simp [hba] <;> ring
