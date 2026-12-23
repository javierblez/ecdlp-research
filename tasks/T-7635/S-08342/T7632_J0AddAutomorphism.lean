import Mathlib

open WeierstrassCurve

namespace J0AddAut

def j0Curve (R : Type*) [CommRing R] (b : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 0
  a₆ := b

theorem j0_cubic_automorphism {F : Type*} [Field F] (b β : F)
    (hβ : β ^ 3 = 1) (x y : F) :
    Affine.Equation (j0Curve F b) (β * x) y ↔
      Affine.Equation (j0Curve F b) x y := by
  rw [Affine.equation_iff, Affine.equation_iff]
  simp only [j0Curve, zero_mul, add_zero]
  rw [mul_pow, hβ, one_mul]

noncomputable def j0PointEquiv {F : Type*} [Field F] [DecidableEq F]
    (b β : F) (hβ : β ^ 3 = 1) (hΔ : (j0Curve F b).Δ ≠ 0) :
    Affine.Point (j0Curve F b) ≃ Affine.Point (j0Curve F b) where
  toFun := fun P => match P with
    | Affine.Point.zero => Affine.Point.zero
    | Affine.Point.some x y h =>
        Affine.Point.some (β * x) y
          ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
            ((j0_cubic_automorphism b β hβ x y).mpr h.1))
  invFun := fun P => match P with
    | Affine.Point.zero => Affine.Point.zero
    | Affine.Point.some x y h =>
        Affine.Point.some (β ^ 2 * x) y
          ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
            ((j0_cubic_automorphism b (β ^ 2) (by
              rw [← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul, hβ, one_pow]) x y).mpr h.1))
  left_inv := fun P => by
    cases P with
    | zero => rfl
    | some x y h =>
        simp only [Affine.Point.some.injEq]
        constructor
        · linear_combination x * hβ
        · trivial
  right_inv := fun P => by
    cases P with
    | zero => rfl
    | some x y h =>
        simp only [Affine.Point.some.injEq]
        constructor
        · linear_combination x * hβ
        · trivial

theorem j0PointEquiv_some {F : Type*} [Field F] [DecidableEq F]
    (b β : F) (hβ : β ^ 3 = 1) (hΔ : (j0Curve F b).Δ ≠ 0)
    (x y : F) (h : Affine.Nonsingular (j0Curve F b) x y) :
    j0PointEquiv b β hβ hΔ (Affine.Point.some x y h) =
      Affine.Point.some (β * x) y
        ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
          ((j0_cubic_automorphism b β hβ x y).mpr h.1)) := rfl

theorem j0PointEquiv_zero {F : Type*} [Field F] [DecidableEq F]
    (b β : F) (hβ : β ^ 3 = 1) (hΔ : (j0Curve F b).Δ ≠ 0) :
    j0PointEquiv b β hβ hΔ 0 = 0 := rfl

lemma beta_ne_zero {F : Type*} [Field F] {β : F} (hβ : β ^ 3 = 1) : β ≠ 0 := by
  intro h
  rw [h] at hβ
  norm_num at hβ

lemma beta_pow_four {F : Type*} [Field F] {β : F} (hβ : β ^ 3 = 1) : β ^ 4 = β := by
  calc β ^ 4 = β ^ 3 * β := by ring
    _ = β := by rw [hβ, one_mul]

lemma j0_negY {F : Type*} [Field F] (b x y : F) :
    Affine.negY (j0Curve F b) x y = -y := by
  simp [j0Curve, Affine.negY]

lemma j0_slope_scale {F : Type*} [Field F] [DecidableEq F] (b β : F) (hβ : β ^ 3 = 1)
    (x₁ x₂ y₁ y₂ : F) :
    Affine.slope (j0Curve F b) (β * x₁) (β * x₂) y₁ y₂ =
      β ^ 2 * Affine.slope (j0Curve F b) x₁ x₂ y₁ y₂ := by
  by_cases hx : x₁ = x₂
  · subst x₂
    by_cases hy : y₁ = Affine.negY (j0Curve F b) x₁ y₂
    · have hy' : y₁ = Affine.negY (j0Curve F b) (β * x₁) y₂ := by
        rw [j0_negY] at hy ⊢; exact hy
      rw [Affine.slope_of_Y_eq rfl hy', Affine.slope_of_Y_eq rfl hy]
      ring
    · have hy' : y₁ ≠ Affine.negY (j0Curve F b) (β * x₁) y₂ := by
        rw [j0_negY] at hy ⊢; exact hy
      rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy]
      simp only [j0Curve, zero_mul, sub_zero, Affine.negY]
      ring_nf
  · have hx' : β * x₁ ≠ β * x₂ := fun h => hx (mul_left_cancel₀ (beta_ne_zero hβ) h)
    have hxsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    field_simp [beta_ne_zero hβ, hxsub]
    ring_nf
    rw [show β ^ 3 = 1 from hβ]
    ring

lemma j0_addX_scale {F : Type*} [Field F] (b β : F) (hβ : β ^ 3 = 1) (x₁ x₂ l : F) :
    Affine.addX (j0Curve F b) (β * x₁) (β * x₂) (β ^ 2 * l) =
      β * Affine.addX (j0Curve F b) x₁ x₂ l := by
  simp only [Affine.addX, j0Curve, zero_mul, sub_zero]
  linear_combination (l ^ 2) * beta_pow_four hβ

lemma j0_negAddY_scale {F : Type*} [Field F] (b β : F) (hβ : β ^ 3 = 1)
    (x₁ x₂ y₁ l : F) :
    Affine.negAddY (j0Curve F b) (β * x₁) (β * x₂) y₁ (β ^ 2 * l) =
      Affine.negAddY (j0Curve F b) x₁ x₂ y₁ l := by
  simp only [Affine.negAddY]
  rw [j0_addX_scale b β hβ]
  linear_combination (l * (Affine.addX (j0Curve F b) x₁ x₂ l - x₁)) * hβ

open Affine.Point

theorem j0PointEquiv_add {F : Type*} [Field F] [DecidableEq F]
    (b β : F) (hβ : β ^ 3 = 1) (hΔ : (j0Curve F b).Δ ≠ 0)
    (P Q : Affine.Point (j0Curve F b)) :
    j0PointEquiv b β hβ hΔ (P + Q) =
      j0PointEquiv b β hβ hΔ P + j0PointEquiv b β hβ hΔ Q := by
  cases P with
  | zero =>
      change j0PointEquiv b β hβ hΔ (0 + Q) =
        j0PointEquiv b β hβ hΔ 0 + j0PointEquiv b β hβ hΔ Q
      rw [zero_add, j0PointEquiv_zero, zero_add]
  | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
          change j0PointEquiv b β hβ hΔ (Affine.Point.some x₁ y₁ h₁ + 0) =
            j0PointEquiv b β hβ hΔ (Affine.Point.some x₁ y₁ h₁) +
              j0PointEquiv b β hβ hΔ 0
          rw [add_zero, j0PointEquiv_zero, add_zero]
      | some x₂ y₂ h₂ =>
          by_cases hxy : x₁ = x₂ ∧ y₁ = Affine.negY (j0Curve F b) x₂ y₂
          · have hxy' : β * x₁ = β * x₂ ∧ y₁ = Affine.negY (j0Curve F b) (β * x₂) y₂ := by
              refine ⟨by rw [hxy.1], ?_⟩
              rw [hxy.2, j0_negY, j0_negY]
            rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2, j0PointEquiv_zero]
            rw [j0PointEquiv_some, j0PointEquiv_some]
            rw [Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
          · rw [Affine.Point.add_some hxy, j0PointEquiv_some,
              j0PointEquiv_some, j0PointEquiv_some]
            have hxy' : ¬ (β * x₁ = β * x₂ ∧ y₁ = Affine.negY (j0Curve F b) (β * x₂) y₂) := by
              intro h
              apply hxy
              refine ⟨mul_left_cancel₀ (beta_ne_zero hβ) h.1, ?_⟩
              simpa [j0Curve, j0_negY] using h.2
            rw [Affine.Point.add_some hxy']
            simp only [Affine.Point.some.injEq]
            constructor
            · rw [j0_slope_scale b β hβ x₁ x₂ y₁ y₂]
              exact (j0_addX_scale b β hβ x₁ x₂
                (Affine.slope (j0Curve F b) x₁ x₂ y₁ y₂)).symm
            · simp only [Affine.addY, j0_negY]
              rw [j0_slope_scale b β hβ x₁ x₂ y₁ y₂]
              rw [j0_negAddY_scale b β hβ x₁ x₂ y₁
                (Affine.slope (j0Curve F b) x₁ x₂ y₁ y₂)]

noncomputable def j0PointAddEquiv {F : Type*} [Field F] [DecidableEq F]
    (b β : F) (hβ : β ^ 3 = 1) (hΔ : (j0Curve F b).Δ ≠ 0) :
    Affine.Point (j0Curve F b) ≃+ Affine.Point (j0Curve F b) where
  toEquiv := j0PointEquiv b β hβ hΔ
  map_add' := j0PointEquiv_add b β hβ hΔ

theorem j0PointAddEquiv_apply {F : Type*} [Field F] [DecidableEq F]
    (b β : F) (hβ : β ^ 3 = 1) (hΔ : (j0Curve F b).Δ ≠ 0)
    (P : Affine.Point (j0Curve F b)) :
    j0PointAddEquiv b β hβ hΔ P = j0PointEquiv b β hβ hΔ P := rfl

theorem j0PointEquiv_cube {F : Type*} [Field F] [DecidableEq F]
    (b β : F) (hβ : β ^ 3 = 1) (hΔ : (j0Curve F b).Δ ≠ 0)
    (P : Affine.Point (j0Curve F b)) :
    j0PointEquiv b β hβ hΔ (j0PointEquiv b β hβ hΔ
      (j0PointEquiv b β hβ hΔ P)) = P := by
  cases P with
  | zero => rfl
  | some x y h =>
      simp only [j0PointEquiv_some, Affine.Point.some.injEq]
      refine ⟨?_, trivial⟩
      ring_nf
      rw [hβ, one_mul]

end J0AddAut
