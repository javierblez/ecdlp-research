import Mathlib

namespace ECDLP.SatoTateMoments

open Real intervalIntegral

/-- Short Weierstrass discriminant `-16 * (4 * a^3 + 27 * b^2)`. -/
def weierstrassDisc (a b : ℤ) : ℤ :=
  -16 * (4 * a ^ 3 + 27 * b ^ 2)

theorem non_cm_curve_disc : weierstrassDisc 1 1 = -496 := by
  norm_num [weierstrassDisc]

theorem cm_j0_curve_disc : weierstrassDisc 0 7 = -21168 := by
  norm_num [weierstrassDisc]

/-! ### Part 1: Exact supersingularity `t_p = 0` for `y^2 = x^3 + b` when `p ≡ 2 (mod 3)` -/

/-- For any prime `p` with `p % 3 = 2`, the exponent `d = (2 * p - 1) / 3` satisfies
    `3 * d = 2 * (p - 1) + 1`, so `x ↦ x^3` and `y ↦ y^d` are mutual inverses on `ZMod p`. -/
theorem cube_inv_pow {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) (x : ZMod p) :
    (x ^ 3) ^ ((2 * p - 1) / 3) = x := by
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hdiv : 3 * ((2 * p - 1) / 3) = 2 * (p - 1) + 1 := by omega
  rw [← pow_mul, hdiv, pow_add, pow_one, mul_comm 2 (p - 1), pow_mul]
  by_cases hx : x = 0
  · subst hx
    have hpos : 0 < 2 * (p - 1) + 1 := by omega
    simp [zero_pow (by omega : p - 1 ≠ 0)]
  · rw [ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]

theorem cube_pow_inv {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) (x : ZMod p) :
    (x ^ ((2 * p - 1) / 3)) ^ 3 = x := by
  rw [← pow_mul, mul_comm, pow_mul]
  exact cube_inv_pow hp3 x

/-- Explicit bijection between `ZMod p` and the affine points of `y^2 = x^3 + b` over `ZMod p`
    whenever `p` is prime with `p % 3 = 2`. -/
def j0AffineEquiv {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) (b : ZMod p) :
    ZMod p ≃ { P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + b } where
  toFun y := ⟨((y ^ 2 - b) ^ ((2 * p - 1) / 3), y), by
    dsimp only
    rw [cube_pow_inv hp3 (y ^ 2 - b)]
    ring⟩
  invFun P := P.1.2
  left_inv y := rfl
  right_inv P := by
    ext
    · dsimp only
      have hsub : P.1.2 ^ 2 - b = P.1.1 ^ 3 := by
        rw [P.2]
        ring
      rw [hsub, cube_inv_pow hp3 P.1.1]
    · rfl

/-- Exact affine point count `#E_aff(F_p) = p` for `y^2 = x^3 + b` when `p ≡ 2 (mod 3)`. -/
theorem j0_affine_card_eq_p {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) (b : ZMod p) :
    Fintype.card { P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + b } = p := by
  rw [← Fintype.card_congr (j0AffineEquiv hp3 b), ZMod.card]

/-- Consequently `#E(F_p) = #E_aff(F_p) + 1 = p + 1` and Frobenius trace `t_p = 0`
    for every prime `p ≡ 2 (mod 3)` and every `b : ZMod p` (including `y^2 = x^3 + 7`). -/
theorem j0_trace_eq_zero_mod3 {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) (b : ZMod p) :
    ((p + 1 : ℤ) - ((Fintype.card { P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + b } : ℤ) + 1)) = 0 := by
  rw [j0_affine_card_eq_p hp3 b]
  ring

/-! ### Part 2: Exact Sato-Tate vs. CM `j = 0` Trigonometric Moment Integrals -/

private theorem hasDerivAt_F2 (θ : ℝ) :
    HasDerivAt (fun t => t / 2 + Real.sin t * Real.cos t / 2) (Real.cos θ ^ 2) θ := by
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ :=
    (hasDerivAt_id θ).div_const 2
  have h2 : HasDerivAt (fun t : ℝ => Real.sin t * Real.cos t / 2)
      ((Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) / 2) θ :=
    ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).div_const 2
  convert h1.add h2 using 1
  have hsc := Real.sin_sq_add_cos_sq θ
  linarith

private theorem hasDerivAt_F4 (θ : ℝ) :
    HasDerivAt
      (fun t => 3 * t / 8 + 3 * Real.sin t * Real.cos t / 8 + Real.sin t * Real.cos t ^ 3 / 4)
      (Real.cos θ ^ 4) θ := by
  have h1 : HasDerivAt (fun t : ℝ => 3 * t / 8) (3 * 1 / 8) θ :=
    ((hasDerivAt_id θ).const_mul 3).div_const 8
  have h2 : HasDerivAt (fun t : ℝ => 3 * Real.sin t * Real.cos t / 8)
      (((3 * Real.cos θ) * Real.cos θ + (3 * Real.sin θ) * (-Real.sin θ)) / 8) θ :=
    (((Real.hasDerivAt_sin θ).const_mul 3).mul (Real.hasDerivAt_cos θ)).div_const 8
  have hcos3 : HasDerivAt (fun t : ℝ => Real.cos t ^ 3)
      (3 * Real.cos θ ^ 2 * (-Real.sin θ)) θ := by
    have h := (Real.hasDerivAt_cos θ).pow 3
    exact h
  have h3 : HasDerivAt (fun t : ℝ => Real.sin t * Real.cos t ^ 3 / 4)
      ((Real.cos θ * Real.cos θ ^ 3 + Real.sin θ * (3 * Real.cos θ ^ 2 * (-Real.sin θ))) / 4) θ :=
    ((Real.hasDerivAt_sin θ).mul hcos3).div_const 4
  convert (h1.add h2).add h3 using 1
  have hsin : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  linear_combination (3 / 8 + (3 / 4) * Real.cos θ ^ 2) * hsin

private theorem hasDerivAt_F6 (θ : ℝ) :
    HasDerivAt
      (fun t => 5 * t / 16 + 5 * Real.sin t * Real.cos t / 16
        + 5 * Real.sin t * Real.cos t ^ 3 / 24 + Real.sin t * Real.cos t ^ 5 / 6)
      (Real.cos θ ^ 6) θ := by
  have h1 : HasDerivAt (fun t : ℝ => 5 * t / 16) (5 * 1 / 16) θ :=
    ((hasDerivAt_id θ).const_mul 5).div_const 16
  have h2 : HasDerivAt (fun t : ℝ => 5 * Real.sin t * Real.cos t / 16)
      (((5 * Real.cos θ) * Real.cos θ + (5 * Real.sin θ) * (-Real.sin θ)) / 16) θ :=
    (((Real.hasDerivAt_sin θ).const_mul 5).mul (Real.hasDerivAt_cos θ)).div_const 16
  have hcos3 : HasDerivAt (fun t : ℝ => Real.cos t ^ 3)
      (3 * Real.cos θ ^ 2 * (-Real.sin θ)) θ := by
    have h := (Real.hasDerivAt_cos θ).pow 3
    exact h
  have h3 : HasDerivAt (fun t : ℝ => 5 * Real.sin t * Real.cos t ^ 3 / 24)
      (((5 * Real.cos θ) * Real.cos θ ^ 3 +
        (5 * Real.sin θ) * (3 * Real.cos θ ^ 2 * (-Real.sin θ))) / 24) θ :=
    (((Real.hasDerivAt_sin θ).const_mul 5).mul hcos3).div_const 24
  have hcos5 : HasDerivAt (fun t : ℝ => Real.cos t ^ 5)
      (5 * Real.cos θ ^ 4 * (-Real.sin θ)) θ := by
    have h := (Real.hasDerivAt_cos θ).pow 5
    exact h
  have h4 : HasDerivAt (fun t : ℝ => Real.sin t * Real.cos t ^ 5 / 6)
      ((Real.cos θ * Real.cos θ ^ 5 + Real.sin θ * (5 * Real.cos θ ^ 4 * (-Real.sin θ))) / 6) θ :=
    ((Real.hasDerivAt_sin θ).mul hcos5).div_const 6
  convert ((h1.add h2).add h3).add h4 using 1
  have hsin : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  linear_combination (5 / 16 + (5 / 8) * Real.cos θ ^ 2 + (5 / 6) * Real.cos θ ^ 4) * hsin

theorem integral_cos_sq_zero_pi :
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2) = Real.pi / 2 := by
  have hint : IntervalIntegrable (fun θ => Real.cos θ ^ 2) MeasureTheory.volume 0 Real.pi :=
    (Real.continuous_cos.pow 2).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_F2 θ) hint]
  simp [Real.sin_pi, Real.sin_zero]

theorem integral_cos_pow4_zero_pi :
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 4) = 3 * Real.pi / 8 := by
  have hint : IntervalIntegrable (fun θ => Real.cos θ ^ 4) MeasureTheory.volume 0 Real.pi :=
    (Real.continuous_cos.pow 4).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_F4 θ) hint]
  simp [Real.sin_pi, Real.sin_zero]

theorem integral_cos_pow6_zero_pi :
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 6) = 5 * Real.pi / 16 := by
  have hint : IntervalIntegrable (fun θ => Real.cos θ ^ 6) MeasureTheory.volume 0 Real.pi :=
    (Real.continuous_cos.pow 6).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_F6 θ) hint]
  simp [Real.sin_pi, Real.sin_zero]

/-- Non-CM Sato-Tate 2nd moment: `(2/π) ∫_0^π cos^2(θ) sin^2(θ) dθ = 1/4`. -/
theorem sato_tate_second_moment :
    (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2 * Real.sin θ ^ 2) = 1 / 4 := by
  have hfun : (fun θ : ℝ => Real.cos θ ^ 2 * Real.sin θ ^ 2) =
      (fun θ : ℝ => Real.cos θ ^ 2 - Real.cos θ ^ 4) := by
    ext θ
    have hsin : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [hsin]; ring
  have hi2 : IntervalIntegrable (fun θ => Real.cos θ ^ 2) MeasureTheory.volume 0 Real.pi :=
    (Real.continuous_cos.pow 2).intervalIntegrable 0 Real.pi
  have hi4 : IntervalIntegrable (fun θ => Real.cos θ ^ 4) MeasureTheory.volume 0 Real.pi :=
    (Real.continuous_cos.pow 4).intervalIntegrable 0 Real.pi
  rw [hfun, intervalIntegral.integral_sub hi2 hi4,
    integral_cos_sq_zero_pi, integral_cos_pow4_zero_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Non-CM Sato-Tate 4th moment: `(2/π) ∫_0^π cos^4(θ) sin^2(θ) dθ = 1/8`. -/
theorem sato_tate_fourth_moment :
    (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 4 * Real.sin θ ^ 2) = 1 / 8 := by
  have hfun : (fun θ : ℝ => Real.cos θ ^ 4 * Real.sin θ ^ 2) =
      (fun θ : ℝ => Real.cos θ ^ 4 - Real.cos θ ^ 6) := by
    ext θ
    have hsin : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [hsin]; ring
  have hi4 : IntervalIntegrable (fun θ => Real.cos θ ^ 4) MeasureTheory.volume 0 Real.pi :=
    (Real.continuous_cos.pow 4).intervalIntegrable 0 Real.pi
  have hi6 : IntervalIntegrable (fun θ => Real.cos θ ^ 6) MeasureTheory.volume 0 Real.pi :=
    (Real.continuous_cos.pow 6).intervalIntegrable 0 Real.pi
  rw [hfun, intervalIntegral.integral_sub hi4 hi6,
    integral_cos_pow4_zero_pi, integral_cos_pow6_zero_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- CM `j = 0` conditional (`p ≡ 1 mod 3`) 2nd moment: `(1/π) ∫_0^π cos^2(θ) dθ = 1/2`. -/
theorem cm_split_second_moment :
    (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2) = 1 / 2 := by
  rw [integral_cos_sq_zero_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- CM `j = 0` conditional (`p ≡ 1 mod 3`) 4th moment: `(1/π) ∫_0^π cos^4(θ) dθ = 3/8`. -/
theorem cm_split_fourth_moment :
    (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 4) = 3 / 8 := by
  rw [integral_cos_pow4_zero_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- Full CM `j = 0` mixture (`1/2` Dirac at `θ = π/2` + `1/2` uniform on `[0, π]`)
    matches Sato-Tate's 2nd moment (`1/4`) but strictly separates at the 4th moment
    (`3/16` vs `1/8`, kurtosis `3` vs `2`). -/
theorem cm_vs_sato_tate_moment_separation :
    ((1 : ℝ) / 2 * 0 + 1 / 2 * (1 / 2) = 1 / 4) ∧
    ((1 : ℝ) / 2 * 0 + 1 / 2 * (3 / 8) = 3 / 16) ∧
    ((1 : ℝ) / 8 < 3 / 16) ∧
    (((1 : ℝ) / 8) / ((1 / 4) ^ 2) = 2) ∧
    (((3 : ℝ) / 16) / ((1 / 4) ^ 2) = 3) := by
  norm_num

end ECDLP.SatoTateMoments
