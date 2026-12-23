import Mathlib

open WeierstrassCurve

namespace J1728Fixed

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

theorem j1728PointEquiv_fixed_some_iff {F : Type*} [Field F] [DecidableEq F]
    (a i : F) (hi : i ^ 2 = -1) (hi1 : i ≠ 1) (h2 : (2 : F) ≠ 0)
    (hΔ : (j1728Curve F a).Δ ≠ 0) (x y : F)
    (h : Affine.Nonsingular (j1728Curve F a) x y) :
    j1728PointEquiv a i hi hΔ (Affine.Point.some x y h) =
      Affine.Point.some x y h ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro heq
    have hsome := j1728PointEquiv_some a i hi hΔ x y h
    have hpeq : Affine.Point.some (-x) (i * y) _ = Affine.Point.some x y h :=
      hsome.symm.trans heq
    have hp := Affine.Point.some.inj hpeq
    have hxneg : -x = x := hp.1
    have hyi : i * y = y := hp.2
    have hx0 : x = 0 := by
      have hx2 : 2 * x = 0 := by linear_combination -hxneg
      rcases mul_eq_zero.mp hx2 with h2z | hxz
      · exact absurd h2z h2
      · exact hxz
    have hy0 : y = 0 := by
      have hy1 : (i - 1) * y = 0 := by linear_combination hyi
      rcases mul_eq_zero.mp hy1 with hi0 | hyz
      · exact absurd (sub_eq_zero.mp hi0) hi1
      · exact hyz
    exact ⟨hx0, hy0⟩
  · rintro ⟨hx0, hy0⟩
    have hcoord1 : -x = x := by rw [hx0]; ring
    have hcoord2 : i * y = y := by rw [hy0, mul_zero]
    rw [j1728PointEquiv_some]
    exact (Affine.Point.some.injEq (-x) (i * y) _ x y h).mpr ⟨hcoord1, hcoord2⟩

theorem j1728PointEquiv_fixed_card {F : Type*} [Field F] [DecidableEq F]
    (a i : F) (hi : i ^ 2 = -1) (hi1 : i ≠ 1) (h2 : (2 : F) ≠ 0)
    (hΔ : (j1728Curve F a).Δ ≠ 0) :
    Nat.card {P : Affine.Point (j1728Curve F a) //
      j1728PointEquiv a i hi hΔ P = P} = 2 := by
  classical
  have h0eq : Affine.Equation (j1728Curve F a) 0 0 := by
    rw [Affine.equation_iff]
    simp [j1728Curve]
  have h0ns : Affine.Nonsingular (j1728Curve F a) 0 0 :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp h0eq
  let f0 : Affine.Point (j1728Curve F a) := Affine.Point.some 0 0 h0ns
  have hf0fixed : j1728PointEquiv a i hi hΔ f0 = f0 := by
    rw [show f0 = Affine.Point.some 0 0 h0ns from rfl, j1728PointEquiv_some]
    rw [Affine.Point.some.injEq]
    constructor <;> ring
  have h0fixed : j1728PointEquiv a i hi hΔ (0 : Affine.Point (j1728Curve F a)) = 0 :=
    j1728PointEquiv_zero a i hi hΔ
  let e : {P : Affine.Point (j1728Curve F a) //
      j1728PointEquiv a i hi hΔ P = P} ≃ Bool :=
    { toFun := fun P => match P.1 with | .zero => false | .some _ _ _ => true
      invFun := fun b => if b then ⟨f0, hf0fixed⟩ else ⟨0, h0fixed⟩
      left_inv := fun P => by
        obtain ⟨P, hP⟩ := P
        cases P with
        | zero => rfl
        | some x y h =>
            have hxy := (j1728PointEquiv_fixed_some_iff a i hi hi1 h2 hΔ x y h).mp hP
            have hPeq : Affine.Point.some x y h = f0 := by
              rw [show f0 = Affine.Point.some 0 0 h0ns from rfl]
              rw [Affine.Point.some.injEq]
              exact ⟨hxy.1, hxy.2⟩
            simp [hPeq, f0]
      right_inv := fun b => by
        cases b <;> simp [f0] }
  have := Nat.card_congr e
  simpa using this

end J1728Fixed
