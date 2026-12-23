import Mathlib

open WeierstrassCurve

namespace J1728AddAut

def j1728Curve (R : Type*) [CommRing R] (a : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := 0

theorem j1728_quartic_automorphism {F : Type*} [Field F] (a i : F)
    (hi : i ^ 2 = -1) (x y : F) :
    Affine.Equation (j1728Curve F a) (-x) (i * y) ↔
      Affine.Equation (j1728Curve F a) x y := by
  rw [Affine.equation_iff, Affine.equation_iff]
  simp only [j1728Curve, zero_mul, add_zero]
  constructor <;> intro h
  · rw [mul_pow, hi] at h
    linear_combination -h
  · rw [mul_pow, hi]
    linear_combination -h

noncomputable def j1728PointEquiv {F : Type*} [Field F] [DecidableEq F]
    (a i : F) (hi : i ^ 2 = -1) (hΔ : (j1728Curve F a).Δ ≠ 0) :
    Affine.Point (j1728Curve F a) ≃ Affine.Point (j1728Curve F a) where
  toFun := fun P => match P with
    | Affine.Point.zero => Affine.Point.zero
    | Affine.Point.some x y h =>
        Affine.Point.some (-x) (i * y)
          ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
            ((j1728_quartic_automorphism a i hi x y).mpr h.1))
  invFun := fun P => match P with
    | Affine.Point.zero => Affine.Point.zero
    | Affine.Point.some x y h =>
        Affine.Point.some (-x) (-i * y)
          ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
            ((j1728_quartic_automorphism a (-i) (by rw [neg_sq, hi]) x y).mpr h.1))
  left_inv := fun P => by
    cases P with
    | zero => rfl
    | some x y h =>
        simp only [Affine.Point.some.injEq]
        constructor
        · ring
        · linear_combination -y * hi
  right_inv := fun P => by
    cases P with
    | zero => rfl
    | some x y h =>
        simp only [Affine.Point.some.injEq]
        constructor
        · ring
        · linear_combination -y * hi

theorem j1728PointEquiv_some {F : Type*} [Field F] [DecidableEq F]
    (a i : F) (hi : i ^ 2 = -1) (hΔ : (j1728Curve F a).Δ ≠ 0)
    (x y : F) (h : Affine.Nonsingular (j1728Curve F a) x y) :
    j1728PointEquiv a i hi hΔ (Affine.Point.some x y h) =
      Affine.Point.some (-x) (i * y)
        ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
          ((j1728_quartic_automorphism a i hi x y).mpr h.1)) := rfl

theorem j1728PointEquiv_zero {F : Type*} [Field F] [DecidableEq F]
    (a i : F) (hi : i ^ 2 = -1) (hΔ : (j1728Curve F a).Δ ≠ 0) :
    j1728PointEquiv a i hi hΔ 0 = 0 := rfl

lemma i_ne_zero {F : Type*} [Field F] {i : F} (hi : i ^ 2 = -1) : i ≠ 0 := by
  intro h; rw [h] at hi; norm_num at hi

lemma j1728_negY {F : Type*} [Field F] (a x y : F) :
    Affine.negY (j1728Curve F a) x y = -y := by
  simp [j1728Curve, Affine.negY]

lemma j1728_slope_scale {F : Type*} [Field F] [DecidableEq F]
    (a i : F) (hi : i ^ 2 = -1) (x₁ x₂ y₁ y₂ : F) :
    Affine.slope (j1728Curve F a) (-x₁) (-x₂) (i * y₁) (i * y₂) =
      (-i) * Affine.slope (j1728Curve F a) x₁ x₂ y₁ y₂ := by
  by_cases hx : x₁ = x₂
  · subst x₂
    by_cases hy : y₁ = Affine.negY (j1728Curve F a) x₁ y₂
    · have hy' : i * y₁ = Affine.negY (j1728Curve F a) (-x₁) (i * y₂) := by
        rw [j1728_negY] at hy ⊢
        rw [hy]; ring
      rw [Affine.slope_of_Y_eq rfl hy', Affine.slope_of_Y_eq rfl hy]
      ring
    · have hy' : i * y₁ ≠ Affine.negY (j1728Curve F a) (-x₁) (i * y₂) := by
        rw [j1728_negY] at hy ⊢
        intro h
        apply hy
        have hi0 := i_ne_zero hi
        have : i * y₁ = i * (-y₂) := by
          calc i * y₁ = -(i * y₂) := h
            _ = i * (-y₂) := by ring
        exact mul_left_cancel₀ hi0 this
      rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy]
      simp only [j1728Curve, zero_mul, sub_zero, neg_sq, Affine.negY]
      by_cases hy0 : y₁ = 0
      · simp [hy0]
      · field_simp [i_ne_zero hi, hy0]
        ring_nf
        rw [hi]
        ring
  · have hx' : -x₁ ≠ -x₂ := fun h => hx (neg_injective h)
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hxsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    field_simp [hxsub]
    ring

lemma j1728_addX_scale {F : Type*} [Field F] (a i : F) (hi : i ^ 2 = -1)
    (x₁ x₂ l : F) :
    Affine.addX (j1728Curve F a) (-x₁) (-x₂) ((-i) * l) =
      -Affine.addX (j1728Curve F a) x₁ x₂ l := by
  simp only [Affine.addX, j1728Curve, zero_mul, add_zero, sub_zero]
  linear_combination (l ^ 2) * hi

lemma j1728_negAddY_scale {F : Type*} [Field F] (a i : F) (hi : i ^ 2 = -1)
    (x₁ x₂ y₁ l : F) :
    Affine.negAddY (j1728Curve F a) (-x₁) (-x₂) (i * y₁) ((-i) * l) =
      i * Affine.negAddY (j1728Curve F a) x₁ x₂ y₁ l := by
  simp only [Affine.negAddY]
  rw [j1728_addX_scale a i hi]
  ring

open Affine.Point

theorem j1728PointEquiv_add {F : Type*} [Field F] [DecidableEq F]
    (a i : F) (hi : i ^ 2 = -1) (hΔ : (j1728Curve F a).Δ ≠ 0)
    (P Q : Affine.Point (j1728Curve F a)) :
    j1728PointEquiv a i hi hΔ (P + Q) =
      j1728PointEquiv a i hi hΔ P + j1728PointEquiv a i hi hΔ Q := by
  cases P with
  | zero =>
      change j1728PointEquiv a i hi hΔ (0 + Q) =
        j1728PointEquiv a i hi hΔ 0 + j1728PointEquiv a i hi hΔ Q
      rw [zero_add, j1728PointEquiv_zero, zero_add]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
        change j1728PointEquiv a i hi hΔ (Affine.Point.some x₁ y₁ h₁ + 0) =
          j1728PointEquiv a i hi hΔ (Affine.Point.some x₁ y₁ h₁) +
            j1728PointEquiv a i hi hΔ 0
        rw [add_zero, j1728PointEquiv_zero, add_zero]
    | some x₂ y₂ h₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = Affine.negY (j1728Curve F a) x₂ y₂
      · have hxy' : -x₁ = -x₂ ∧ i * y₁ = Affine.negY (j1728Curve F a) (-x₂) (i * y₂) := by
          refine ⟨by rw [hxy.1], ?_⟩
          rw [j1728_negY] at hxy ⊢
          rw [hxy.2]; ring
        rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2, j1728PointEquiv_zero]
        rw [j1728PointEquiv_some, j1728PointEquiv_some]
        rw [Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
      · rw [Affine.Point.add_some hxy, j1728PointEquiv_some,
          j1728PointEquiv_some, j1728PointEquiv_some]
        have hxy' : ¬ (-x₁ = -x₂ ∧ i * y₁ = Affine.negY (j1728Curve F a) (-x₂) (i * y₂)) := by
          intro h
          apply hxy
          have hxeq : x₁ = x₂ := neg_injective h.1
          refine ⟨hxeq, ?_⟩
          rw [j1728_negY] at hxy ⊢
          have h' : i * y₁ = -(i * y₂) := by
            simpa [j1728Curve, j1728_negY] using h.2
          have : i * y₁ = i * (-y₂) := by
            calc i * y₁ = -(i * y₂) := h'
              _ = i * (-y₂) := by ring
          exact mul_left_cancel₀ (i_ne_zero hi) this
        rw [Affine.Point.add_some hxy']
        simp only [Affine.Point.some.injEq]
        constructor
        · rw [j1728_slope_scale a i hi x₁ x₂ y₁ y₂]
          exact (j1728_addX_scale a i hi x₁ x₂
            (Affine.slope (j1728Curve F a) x₁ x₂ y₁ y₂)).symm
        · simp only [Affine.addY, j1728_negY]
          rw [j1728_slope_scale a i hi x₁ x₂ y₁ y₂]
          rw [j1728_negAddY_scale a i hi x₁ x₂ y₁
            (Affine.slope (j1728Curve F a) x₁ x₂ y₁ y₂)]
          ring

noncomputable def j1728PointAddEquiv {F : Type*} [Field F] [DecidableEq F]
    (a i : F) (hi : i ^ 2 = -1) (hΔ : (j1728Curve F a).Δ ≠ 0) :
    Affine.Point (j1728Curve F a) ≃+ Affine.Point (j1728Curve F a) where
  toEquiv := j1728PointEquiv a i hi hΔ
  map_add' := j1728PointEquiv_add a i hi hΔ

theorem j1728PointAddEquiv_apply {F : Type*} [Field F] [DecidableEq F]
    (a i : F) (hi : i ^ 2 = -1) (hΔ : (j1728Curve F a).Δ ≠ 0)
    (P : Affine.Point (j1728Curve F a)) :
    j1728PointAddEquiv a i hi hΔ P = j1728PointEquiv a i hi hΔ P := rfl

theorem j1728PointEquiv_sq {F : Type*} [Field F] [DecidableEq F]
    (a i : F) (hi : i ^ 2 = -1) (hΔ : (j1728Curve F a).Δ ≠ 0)
    (P : Affine.Point (j1728Curve F a)) :
    j1728PointEquiv a i hi hΔ (j1728PointEquiv a i hi hΔ P) = -P := by
  cases P with
  | zero => rfl
  | some x y h =>
      simp only [j1728PointEquiv_some, Affine.Point.neg_some]
      simp only [Affine.Point.some.injEq]
      refine ⟨by ring, ?_⟩
      simp only [j1728Curve, Affine.negY]
      linear_combination y * hi

theorem j1728PointEquiv_four {F : Type*} [Field F] [DecidableEq F]
    (a i : F) (hi : i ^ 2 = -1) (hΔ : (j1728Curve F a).Δ ≠ 0)
    (P : Affine.Point (j1728Curve F a)) :
    j1728PointEquiv a i hi hΔ (j1728PointEquiv a i hi hΔ
      (j1728PointEquiv a i hi hΔ (j1728PointEquiv a i hi hΔ P))) = P := by
  rw [j1728PointEquiv_sq a i hi hΔ
    (j1728PointEquiv a i hi hΔ (j1728PointEquiv a i hi hΔ P))]
  rw [j1728PointEquiv_sq a i hi hΔ P, neg_neg]

end J1728AddAut
