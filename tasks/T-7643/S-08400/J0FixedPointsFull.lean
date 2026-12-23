import Mathlib

open WeierstrassCurve

namespace J0FixedFull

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

theorem j0PointEquiv_fixed_some_iff {F : Type*} [Field F] [DecidableEq F]
    (b β : F) (hβ : β ^ 3 = 1) (hβ1 : β ≠ 1) (hΔ : (j0Curve F b).Δ ≠ 0)
    (x y : F) (h : Affine.Nonsingular (j0Curve F b) x y) :
    j0PointEquiv b β hβ hΔ (Affine.Point.some x y h) =
      Affine.Point.some x y h ↔ x = 0 := by
  constructor
  · intro heq
    have hsome := j0PointEquiv_some b β hβ hΔ x y h
    have hpeq : Affine.Point.some (β * x) y _ = Affine.Point.some x y h :=
      hsome.symm.trans heq
    have hcoord : β * x = x := (Affine.Point.some.inj hpeq).1
    have h0 : (β - 1) * x = 0 := by linear_combination hcoord
    rcases mul_eq_zero.mp h0 with hb | hx0
    · exact absurd (sub_eq_zero.mp hb) hβ1
    · exact hx0
  · intro hx0
    have hcoord : β * x = x := by rw [hx0, mul_zero]
    rw [j0PointEquiv_some]
    exact (Affine.Point.some.injEq (β * x) y _ x y h).mpr ⟨hcoord, rfl⟩

lemma j0PointEquiv_fixed_card_square {F : Type*} [Field F] [DecidableEq F]
    (b β : F) (hβ : β ^ 3 = 1) (hβ1 : β ≠ 1) (hΔ : (j0Curve F b).Δ ≠ 0)
    (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hsq : ∃ y : F, y * y = b) :
    Nat.card {P : Affine.Point (j0Curve F b) //
      j0PointEquiv b β hβ hΔ P = P} = 3 := by
  classical
  obtain ⟨y0, hy0⟩ := hsq
  have hy0sq : y0 ^ 2 = b := by simpa [pow_two] using hy0
  have hy0ne : y0 ≠ 0 := by
    intro h
    apply hb
    rw [← hy0sq, h]
    ring
  have hne_neg : y0 ≠ -y0 := by
    intro h
    have h2y : (2 : F) * y0 = 0 := by linear_combination h
    exact hy0ne ((mul_eq_zero.mp h2y).resolve_left h2)
  have h0eq : Affine.Equation (j0Curve F b) 0 y0 := by
    rw [Affine.equation_iff]
    simp [j0Curve, hy0sq]
  have h0negeq : Affine.Equation (j0Curve F b) 0 (-y0) := by
    rw [Affine.equation_iff]
    simp [j0Curve, hy0sq]
  have hns0 : Affine.Nonsingular (j0Curve F b) 0 y0 :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp h0eq
  have hnsneg : Affine.Nonsingular (j0Curve F b) 0 (-y0) :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp h0negeq
  let p0 : Affine.Point (j0Curve F b) := Affine.Point.some 0 y0 hns0
  let pneg : Affine.Point (j0Curve F b) := Affine.Point.some 0 (-y0) hnsneg
  have hp0fixed : j0PointEquiv b β hβ hΔ p0 = p0 := by
    have h' : j0PointEquiv b β hβ hΔ (Affine.Point.some 0 y0 hns0) =
        Affine.Point.some 0 y0 hns0 := by
      rw [j0PointEquiv_some]
      exact (Affine.Point.some.injEq _ _ _ _ _ _).mpr ⟨by ring, rfl⟩
    simpa [p0] using h'
  have hpnegfixed : j0PointEquiv b β hβ hΔ pneg = pneg := by
    have h' : j0PointEquiv b β hβ hΔ (Affine.Point.some 0 (-y0) hnsneg) =
        Affine.Point.some 0 (-y0) hnsneg := by
      rw [j0PointEquiv_some]
      exact (Affine.Point.some.injEq _ _ _ _ _ _).mpr ⟨by ring, rfl⟩
    simpa [pneg] using h'
  have h0fixed : j0PointEquiv b β hβ hΔ (0 : Affine.Point (j0Curve F b)) = 0 :=
    j0PointEquiv_zero b β hβ hΔ
  have hy_cases : ∀ (y : F) (h : Affine.Nonsingular (j0Curve F b) 0 y),
      y = y0 ∨ y = -y0 := by
    intro y h
    have hyb_eq : Affine.Equation (j0Curve F b) 0 y := h.1
    have hyb : y ^ 2 = b := by
      rw [Affine.equation_iff] at hyb_eq
      simpa [j0Curve, pow_two] using hyb_eq
    have h3 : (y - y0) * (y + y0) = 0 := by
      linear_combination hyb - hy0sq
    rcases mul_eq_zero.mp h3 with hminus | hplus
    · left; exact sub_eq_zero.mp hminus
    · right; linear_combination hplus
  let e : {P : Affine.Point (j0Curve F b) //
      j0PointEquiv b β hβ hΔ P = P} ≃ Option Bool :=
    { toFun := fun P => match P.1 with
        | .zero => none
        | .some x y h => if y = y0 then some false else some true
      invFun := fun c => match c with
        | none => ⟨0, h0fixed⟩
        | some false => ⟨p0, hp0fixed⟩
        | some true => ⟨pneg, hpnegfixed⟩
      left_inv := fun P => by
        obtain ⟨P, hP⟩ := P
        cases P with
        | zero => rfl
        | some x y h =>
            have hx0 := (j0PointEquiv_fixed_some_iff b β hβ hβ1 hΔ x y h).mp hP
            cases hx0
            rcases hy_cases y h with hy | hy
            · cases hy
              apply Subtype.ext
              dsimp only
              simp only [ite_true]
              change Affine.Point.some 0 y0 hns0 = Affine.Point.some 0 y0 h
              exact (Affine.Point.some.injEq (W' := j0Curve F b)
                0 y0 hns0 0 y0 h).mpr ⟨rfl, rfl⟩
            · cases hy
              have hyne : (-y0) ≠ y0 := fun hh => hne_neg hh.symm
              apply Subtype.ext
              dsimp only
              simp only [hyne, ite_false]
              change Affine.Point.some 0 (-y0) hnsneg = Affine.Point.some 0 (-y0) h
              exact (Affine.Point.some.injEq (W' := j0Curve F b)
                0 (-y0) hnsneg 0 (-y0) h).mpr ⟨rfl, rfl⟩
      right_inv := fun c => by
        cases c with
        | none => rfl
        | some b0 =>
            cases b0
            · simp [p0]
            · have hyne : (-y0) ≠ y0 := fun h => hne_neg h.symm
              simp [pneg, hyne] }
  have hcard := Nat.card_congr e
  rw [hcard]
  simp

lemma j0PointEquiv_fixed_card_nonsquare {F : Type*} [Field F] [DecidableEq F]
    (b β : F) (hβ : β ^ 3 = 1) (hβ1 : β ≠ 1) (hΔ : (j0Curve F b).Δ ≠ 0)
    (hnsq : ¬ ∃ y : F, y * y = b) :
    Nat.card {P : Affine.Point (j0Curve F b) //
      j0PointEquiv b β hβ hΔ P = P} = 1 := by
  classical
  have h0fixed : j0PointEquiv b β hβ hΔ (0 : Affine.Point (j0Curve F b)) = 0 :=
    j0PointEquiv_zero b β hβ hΔ
  let e : {P : Affine.Point (j0Curve F b) //
      j0PointEquiv b β hβ hΔ P = P} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨0, h0fixed⟩
      left_inv := fun P => by
        obtain ⟨P, hP⟩ := P
        cases P with
        | zero => rfl
        | some x y h =>
            have hx0 := (j0PointEquiv_fixed_some_iff b β hβ hβ1 hΔ x y h).mp hP
            cases hx0
            have hyb_eq : Affine.Equation (j0Curve F b) 0 y := h.1
            have hyb : y ^ 2 = b := by
              rw [Affine.equation_iff] at hyb_eq
              simpa [j0Curve, pow_two] using hyb_eq
            exact absurd ⟨y, by simpa [pow_two] using hyb⟩ hnsq
      right_inv := fun u => by
        cases u
        rfl }
  have hcard := Nat.card_congr e
  simpa using hcard

theorem j0PointEquiv_fixed_card_dichotomy {F : Type*} [Field F] [DecidableEq F]
    (b β : F) (hβ : β ^ 3 = 1) (hβ1 : β ≠ 1) (hΔ : (j0Curve F b).Δ ≠ 0)
    (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) :
    ((∃ y : F, y * y = b) ∧
        Nat.card {P : Affine.Point (j0Curve F b) //
          j0PointEquiv b β hβ hΔ P = P} = 3) ∨
      ((¬ ∃ y : F, y * y = b) ∧
        Nat.card {P : Affine.Point (j0Curve F b) //
          j0PointEquiv b β hβ hΔ P = P} = 1) := by
  by_cases hsq : ∃ y : F, y * y = b
  · exact Or.inl ⟨hsq, j0PointEquiv_fixed_card_square b β hβ hβ1 hΔ h2 hb hsq⟩
  · exact Or.inr ⟨hsq, j0PointEquiv_fixed_card_nonsquare b β hβ hβ1 hΔ hsq⟩

end J0FixedFull
