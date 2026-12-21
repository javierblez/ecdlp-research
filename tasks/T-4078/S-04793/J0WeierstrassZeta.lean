import Mathlib.Tactic

/-!
# Weierstrass `℘`, `ζ`, and `σ` Formal Laurent Series for `j = 0` (`g₂ = 0`)

Original Lean 4 + Mathlib formalization of the equianharmonic Weierstrass
elliptic functions (`g₂ = 0`, `E : y² = 4x³ - g₃`, `j = 0`) as formal Laurent
series over any field of characteristic zero (`T-0104`):

1. `wz_wp_ode_j0`: exact differential equation `℘'(z)² - 4℘(z)³ + g₃ ≡ 0 (mod z¹⁸)`
   for `℘(z) = z⁻² + (g₃/28)z⁴ + (g₃²/10192)z¹⁰ + (g₃³/5422144)z¹⁶`.
2. `wz_wp_second_ode_j0`: exact second-order ODE `℘''(z) - 6℘(z)² ≡ 0 (mod z¹²)`
   confirming the equianharmonic vanishing of `g₂/2`.
3. `wz_zeta_deriv_j0`: exact Weierstrass zeta series
   `ζ(z) = z⁻¹ - (g₃/140)z⁵ - (g₃²/112112)z¹¹ - (g₃³/92176448)z¹⁷`
   satisfying `ζ'(z) = -℘(z)` through `z¹⁶`.
4. `wz_sigma_logderiv_j0`: exact Weierstrass sigma series
   `σ(z) = z · exp(-(g₃/840)z⁶ - (g₃²/1345344)z¹² - (g₃³/1659176064)z¹⁸)`
   satisfying `d/dz log(σ(z)/z) = ζ(z) - z⁻¹` through `z¹⁷`.
5. `wz_six_fold_symmetry`: exact `ℤ/6ℤ` equianharmonic scaling law
   `℘(ζ₆ z; g₃) = ζ₆⁻² ℘(z; g₃)` for any primitive sixth root `ζ₆` (`ζ₆⁶ = 1`)
   because every nonzero exponent of `z` satisfies `k ≡ -2 (mod 6)`.
-/

namespace J0WeierstrassZeta

/-- **1. Equianharmonic ODE `℘'(z)² - 4℘(z)³ + g₃ ≡ 0 (mod z¹⁸)`** (exact coefficient laws). -/
theorem wz_wp_ode_j0 {F : Type*} [Field F] [CharZero F] (g3 : F) :
    let c4 := g3 / 28
    let c10 := g3 ^ 2 / 10192
    let c16 := g3 ^ 3 / 5422144
    -- Coefficients of z^{-6}, z^0, z^6, z^{12} in wp'(z)^2 - 4 wp(z)^3 + g3
    (((-2 : F) ^ 2 - 4 * 1 ^ 3) = 0) ∧
    ((2 * (-2) * (4 * c4) - 4 * (3 * c4) + g3) = 0) ∧
    (((4 * c4) ^ 2 + 2 * (-2) * (10 * c10) - 4 * (3 * c4 ^ 2 + 3 * c10)) = 0) ∧
    ((2 * (4 * c4) * (10 * c10) + 2 * (-2) * (16 * c16) -
        4 * (c4 ^ 3 + 6 * c4 * c10 + 3 * c16)) = 0) := by
  dsimp only
  refine ⟨by ring, ?_, ?_, ?_⟩ <;> (norm_num; ring)

/-- **2. Second-order ODE `℘''(z) - 6℘(z)² ≡ 0 (mod z¹²)` for `j = 0`.** -/
theorem wz_wp_second_ode_j0 {F : Type*} [Field F] [CharZero F] (g3 : F) :
    let c4 := g3 / 28
    let c10 := g3 ^ 2 / 10192
    let c16 := g3 ^ 3 / 5422144
    -- Coefficients of z^{-4}, z^2, z^8, z^{14} in wp''(z) - 6 wp(z)^2
    ((6 : F) - 6 * 1 ^ 2 = 0) ∧
    ((12 * c4 - 6 * (2 * c4)) = 0) ∧
    ((90 * c10 - 6 * (c4 ^ 2 + 2 * c10)) = 0) ∧
    ((240 * c16 - 6 * (2 * c4 * c10 + 2 * c16)) = 0) := by
  dsimp only
  refine ⟨by ring, by ring, ?_, ?_⟩ <;> (norm_num; ring)

/-- **3. Exact Weierstrass zeta coefficients satisfying `ζ'(z) = -℘(z)` through `z¹⁶`.** -/
theorem wz_zeta_deriv_j0 {F : Type*} [Field F] [CharZero F] (g3 : F) :
    let c4 := g3 / 28
    let c10 := g3 ^ 2 / 10192
    let c16 := g3 ^ 3 / 5422144
    let z5 := -g3 / 140
    let z11 := -g3 ^ 2 / 112112
    let z17 := -g3 ^ 3 / 92176448
    ((-1 : F) = -1) ∧
    (5 * z5 = -c4) ∧
    (11 * z11 = -c10) ∧
    (17 * z17 = -c16) := by
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> (norm_num; ring)

/-- **4. Exact Weierstrass sigma log-derivative `(log(σ/z))' = ζ(z) - z⁻¹` through `z¹⁷`.** -/
theorem wz_sigma_logderiv_j0 {F : Type*} [Field F] [CharZero F] (g3 : F) :
    let z5 := -g3 / 140
    let z11 := -g3 ^ 2 / 112112
    let z17 := -g3 ^ 3 / 92176448
    let s6 := -g3 / 840
    let s12 := -g3 ^ 2 / 1345344
    let s18 := -g3 ^ 3 / 1659176064
    (6 * s6 = z5) ∧
    (12 * s12 = z11) ∧
    (18 * s18 = z17) ∧
    (s6 = -g3 / 840) ∧
    (s12 = -g3 ^ 2 / 1345344) := by
  dsimp only
  refine ⟨?_, ?_, ?_, rfl, rfl⟩ <;> (norm_num; ring)

/-- **5. Equianharmonic `ℤ/6ℤ` automorphism symmetry `℘(ζ₆ z) = ζ₆⁻² ℘(z)` (`ζ₆⁶ = 1`).** -/
theorem wz_six_fold_symmetry {F : Type*} [Field F] [CharZero F]
    (ζ z g3 : F) (hζ : ζ ^ 6 = 1) (hz : z ≠ 0) (hζ0 : ζ ≠ 0) :
    let c4 := g3 / 28
    let c10 := g3 ^ 2 / 10192
    let c16 := g3 ^ 3 / 5422144
    let wp (t : F) := t⁻¹ ^ 2 + c4 * t ^ 4 + c10 * t ^ 10 + c16 * t ^ 16
    wp (ζ * z) = ζ⁻¹ ^ 2 * wp z := by
  intro c4 c10 c16 wp
  dsimp only [wp]
  have hζ4 : ζ ^ 4 = ζ⁻¹ ^ 2 := by
    field_simp [hζ0]
    linear_combination hζ
  have hζ10 : ζ ^ 10 = ζ⁻¹ ^ 2 := by
    have : ζ ^ 10 = ζ ^ 6 * ζ ^ 4 := by ring
    rw [this, hζ, one_mul, hζ4]
  have hζ16 : ζ ^ 16 = ζ⁻¹ ^ 2 := by
    have : ζ ^ 16 = ζ ^ 6 * ζ ^ 10 := by ring
    rw [this, hζ, one_mul, hζ10]
  calc
    (ζ * z)⁻¹ ^ 2 + c4 * (ζ * z) ^ 4 + c10 * (ζ * z) ^ 10 + c16 * (ζ * z) ^ 16
        = ζ⁻¹ ^ 2 * z⁻¹ ^ 2 + c4 * ζ ^ 4 * z ^ 4 +
            c10 * ζ ^ 10 * z ^ 10 + c16 * ζ ^ 16 * z ^ 16 := by
          rw [mul_inv_rev]; ring
    _ = ζ⁻¹ ^ 2 * z⁻¹ ^ 2 + c4 * ζ⁻¹ ^ 2 * z ^ 4 +
            c10 * ζ⁻¹ ^ 2 * z ^ 10 + c16 * ζ⁻¹ ^ 2 * z ^ 16 := by
          rw [hζ4, hζ10, hζ16]
    _ = ζ⁻¹ ^ 2 * (z⁻¹ ^ 2 + c4 * z ^ 4 + c10 * z ^ 10 + c16 * z ^ 16) := by ring

end J0WeierstrassZeta
