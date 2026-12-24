import Mathlib

/-! # T-7772 (D-08): Explicit 2-Isogeny, 2-Descent Homomorphism, and Weak Mordell-Weil on `y² = x(x² + ax + b)` -/

namespace TwoIsogenyDescent

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

/-! ### Part 1: Curve Setup -/

def curveE (a b : ℤ) : Affine ℚ where
  a₁ := 0; a₂ := (a : ℚ); a₃ := 0; a₄ := (b : ℚ); a₆ := 0
abbrev curveE' (a b : ℤ) : Affine ℚ := curveE (-2 * a) (a ^ 2 - 4 * b)
abbrev E (a b : ℤ) := (curveE a b).Point
abbrev E' (a b : ℤ) := (curveE' a b).Point
abbrev mkP {a b : ℤ} (x y : ℚ) (h : (curveE a b).Nonsingular x y) : E a b := Point.some x y h

lemma cEq (a b : ℤ) (x y : ℚ) :
    (curveE a b).Equation x y ↔ y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x := by
  simp only [curveE, Affine.equation_iff]; constructor <;> intro h <;> linarith

lemma cNegY (a b : ℤ) (x y : ℚ) : (curveE a b).negY x y = -y := by
  simp [curveE, Affine.negY]

lemma cAddX (a b : ℤ) (x₁ x₂ L : ℚ) :
    (curveE a b).addX x₁ x₂ L = L ^ 2 - (a : ℚ) - x₁ - x₂ := by
  simp only [curveE, Affine.addX]; ring

lemma cAddY (a b : ℤ) (x₁ x₂ y₁ L : ℚ) :
    (curveE a b).addY x₁ x₂ y₁ L = -(L * ((curveE a b).addX x₁ x₂ L - x₁) + y₁) := by
  simp only [curveE, Affine.addY, Affine.negAddY, Affine.negY, Affine.addX]; ring

lemma cSlopeNe (a b : ℤ) {x₁ x₂ y₁ y₂ : ℚ} (hx : x₁ ≠ x₂) :
    (curveE a b).slope x₁ x₂ y₁ y₂ = (y₂ - y₁) / (x₂ - x₁) := by
  have h1 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have h2 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  simp only [Affine.slope, hx, ↓reduceIte]; field_simp [h1, h2]; ring

lemma cSlopeSelf (a b : ℤ) {x y : ℚ} (hy : y ≠ 0) :
    (curveE a b).slope x x y y = (3 * x ^ 2 + 2 * (a : ℚ) * x + (b : ℚ)) / (2 * y) := by
  have hyn : y ≠ -y := fun h => hy (by linarith)
  have h2y : (2 : ℚ) * y ≠ 0 := mul_ne_zero two_ne_zero hy
  simp only [Affine.slope, cNegY, ↓reduceIte, hyn]
  simp only [curveE]
  field_simp [h2y]; ring

theorem cNS {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    {x y : ℚ} (heq : y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x) :
    (curveE a b).Nonsingular x y := by
  rw [Affine.nonsingular_iff]
  refine ⟨(cEq a b x y).mpr heq, ?_⟩
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hdQ : (a : ℚ) ^ 2 - 4 * (b : ℚ) ≠ 0 := by exact_mod_cast hdisc
  simp only [curveE, Affine.polynomialX, Affine.polynomialY]
  by_contra h; push Not at h; obtain ⟨hx0, hy0⟩ := h
  have hy_zero : y = 0 := by
    simp only [evalEval, eval_add, eval_sub, eval_mul,
      eval_pow, eval_X, eval_C, eval_ofNat,
      eval_zero, zero_mul, add_zero, sub_zero] at hy0
    linarith
  have hderiv : 3 * x ^ 2 + 2 * (a : ℚ) * x + (b : ℚ) = 0 := by
    simp only [evalEval, eval_add, eval_sub, eval_mul,
      eval_pow, eval_X, eval_C, eval_ofNat,
      eval_zero, eval_neg, zero_mul, add_zero, sub_zero] at hx0
    linarith
  have hcubic : x * (x ^ 2 + (a : ℚ) * x + (b : ℚ)) = 0 := by rw [hy_zero] at heq; linarith
  rcases mul_eq_zero.mp hcubic with rfl | hquad
  · exact hbQ (by linarith)
  · have hlin : x * (2 * x + (a : ℚ)) = 0 := by linear_combination hderiv - hquad
    have hx_ne : x ≠ 0 := fun hx' => hbQ (by subst hx'; linarith)
    have h2xa : 2 * x + (a : ℚ) = 0 := (mul_eq_zero.mp hlin).resolve_left hx_ne
    exact hdQ (by linear_combination (2 * x + (a : ℚ)) * h2xa - 4 * hquad)

lemma dpv {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (a ^ 2 - 4 * b ≠ 0) ∧ ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0) :=
  ⟨hdisc, by rw [show (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b by ring]; exact mul_ne_zero (by decide) hb⟩

lemma cNeg {a b : ℤ} {x y : ℚ} (h : (curveE a b).Nonsingular x y) :
    -(mkP x y h) =
      mkP x (-y) (by have hn := ((curveE a b).nonsingular_neg x y).mpr h; rwa [cNegY] at hn) := by
  rw [Point.neg_some]; congr 1; exact cNegY a b x y

def pointT (a b : ℤ) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) : E a b :=
  .some 0 0 (cNS hb hdisc (by ring))

lemma zeroEqT {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    {y : ℚ} (h : (curveE a b).Nonsingular 0 y) :
    Point.some (W' := curveE a b) 0 y h = pointT a b hb hdisc := by
  have hy : y = 0 := sq_eq_zero_iff.mp (by have e := (cEq a b 0 y).mp h.1; linarith)
  subst hy; rfl

lemma same_x_cases {a b : ℤ} {x y₁ y₂ : ℚ}
    (h₁ : (curveE a b).Nonsingular x y₁) (h₂ : (curveE a b).Nonsingular x y₂) :
    Point.some (W' := curveE a b) x y₁ h₁ = .some x y₂ h₂ ∨
      Point.some (W' := curveE a b) x y₁ h₁ = -(.some x y₂ h₂) := by
  have e1 := (cEq a b x y₁).mp h₁.1
  have e2 := (cEq a b x y₂).mp h₂.1
  have hsq : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination e1 - e2
  rcases mul_eq_zero.mp hsq with hsub | hadd
  · left; congr 1; linarith
  · right; rw [cNeg]; congr 1; linarith

theorem pointT_neg (a b : ℤ) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    -(pointT a b hb hdisc) = pointT a b hb hdisc := by
  unfold pointT; rw [cNeg]; simp

theorem pointT_add_pointT (a b : ℤ) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    pointT a b hb hdisc + pointT a b hb hdisc = 0 := by
  nth_rw 2 [← pointT_neg a b hb hdisc]; exact add_neg_cancel _

theorem pointT_add_some {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    {x y : ℚ} (hx : x ≠ 0) (h : (curveE a b).Nonsingular x y) :
    pointT a b hb hdisc + .some x y h =
      .some ((b : ℚ) / x) (-(b : ℚ) * y / x ^ 2)
        (cNS hb hdisc (by
          have heq := (cEq a b x y).mp h.1
          have h1 : (-(b : ℚ) * y / x ^ 2) ^ 2 = (b : ℚ) ^ 2 * y ^ 2 / x ^ 4 := by ring
          rw [h1, heq]; field_simp [hx]; ring)) := by
  unfold pointT
  have h0x : (0 : ℚ) ≠ x := Ne.symm hx
  have heq := (cEq a b x y).mp h.1
  rw [Point.add_of_X_ne h0x]; congr 1
  · rw [cSlopeNe a b h0x, cAddX]; simp only [sub_zero, zero_sub]
    have h1 : (y / x) ^ 2 = y ^ 2 / x ^ 2 := by ring
    rw [h1, heq]; field_simp [hx]; ring
  · rw [cSlopeNe a b h0x, cAddY, cAddX]; simp only [sub_zero, zero_sub, add_zero]
    have h1 : (y / x) ^ 2 = y ^ 2 / x ^ 2 := by ring
    rw [h1, heq]; field_simp [hx]; ring

lemma addX_self_eq {a b : ℤ} {x y : ℚ} (hy : y ≠ 0)
    (heq : y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x) :
    (curveE a b).addX x x ((curveE a b).slope x x y y) = (x ^ 2 - (b : ℚ)) ^ 2 / (4 * y ^ 2) := by
  rw [cSlopeSelf a b hy, cAddX]
  have h1 : ((3 * x ^ 2 + 2 * (a : ℚ) * x + (b : ℚ)) / (2 * y)) ^ 2 =
      (3 * x ^ 2 + 2 * (a : ℚ) * x + (b : ℚ)) ^ 2 / (4 * y ^ 2) := by ring
  rw [h1]; field_simp [hy]; rw [heq]; ring

lemma addY_self_eq {a b : ℤ} {x y : ℚ} (hy : y ≠ 0)
    (heq : y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x) :
    (curveE a b).addY x x y ((curveE a b).slope x x y y) =
      (x ^ 2 - (b : ℚ)) * (x ^ 4 + 2 * (a : ℚ) * x ^ 3 + 6 * (b : ℚ) * x ^ 2 +
        2 * (a : ℚ) * (b : ℚ) * x + (b : ℚ) ^ 2) / (8 * y ^ 3) := by
  rw [cSlopeSelf a b hy, cAddY, cAddX]
  have h1 : ((3 * x ^ 2 + 2 * (a : ℚ) * x + (b : ℚ)) / (2 * y)) ^ 2 =
      (3 * x ^ 2 + 2 * (a : ℚ) * x + (b : ℚ)) ^ 2 / (4 * y ^ 2) := by ring
  rw [h1]; field_simp [hy]
  have h4 : y ^ 4 = (x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x) ^ 2 := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, heq]
  rw [h4, heq]; ring

theorem some_add_self {a b : ℤ} {x y : ℚ} (hy : y ≠ 0) (h : (curveE a b).Nonsingular x y) :
    mkP x y h + .some x y h =
      .some ((x ^ 2 - (b : ℚ)) ^ 2 / (4 * y ^ 2))
        ((x ^ 2 - (b : ℚ)) *
          (x ^ 4 + 2 * (a : ℚ) * x ^ 3 + 6 * (b : ℚ) * x ^ 2 +
            2 * (a : ℚ) * (b : ℚ) * x + (b : ℚ) ^ 2) / (8 * y ^ 3))
        (by
          have heq := (cEq a b x y).mp h.1
          have hyn : y ≠ (curveE a b).negY x y := by rw [cNegY]; intro hc; exact hy (by linarith)
          have hns := (curveE a b).nonsingular_add h h (fun hc => hyn hc.2)
          rwa [addX_self_eq hy heq, addY_self_eq hy heq] at hns) := by
  have heq := (cEq a b x y).mp h.1
  have hyn : y ≠ (curveE a b).negY x y := by rw [cNegY]; intro hc; exact hy (by linarith)
  rw [Point.add_of_Y_ne hyn]; congr 1
  · exact addX_self_eq hy heq
  · exact addY_self_eq hy heq

theorem doubling_x_eq_sq {a b : ℤ} {x y : ℚ} (hy : y ≠ 0)
    (heq : y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x) :
    (curveE a b).addX x x ((curveE a b).slope x x y y) = ((x ^ 2 - (b : ℚ)) / (2 * y)) ^ 2 := by
  rw [addX_self_eq hy heq]; ring

/-! ### Part 2: 2-Isogeny `φ` and Dual `φ̂` -/

theorem phi_equation {a b : ℤ} {x y : ℚ} (hx : x ≠ 0)
    (heq : y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x) :
    (y * (x ^ 2 - (b : ℚ)) / x ^ 2) ^ 2 =
      (y ^ 2 / x ^ 2) ^ 3 + ((-2 * a : ℤ) : ℚ) * (y ^ 2 / x ^ 2) ^ 2 +
        ((a ^ 2 - 4 * b : ℤ) : ℚ) * (y ^ 2 / x ^ 2) := by
  have hX : y ^ 2 / x ^ 2 = x + (a : ℚ) + (b : ℚ) / x := by field_simp [hx]; linarith
  have hmid : ((y ^ 2 / x ^ 2) - (a : ℚ)) ^ 2 - 4 * (b : ℚ) = (x ^ 2 - (b : ℚ)) ^ 2 / x ^ 2 := by
    rw [hX]; field_simp [hx]; ring
  push_cast
  calc (y * (x ^ 2 - (b : ℚ)) / x ^ 2) ^ 2
      = (y ^ 2 / x ^ 2) * ((x ^ 2 - (b : ℚ)) ^ 2 / x ^ 2) := by ring
    _ = (y ^ 2 / x ^ 2) * (((y ^ 2 / x ^ 2) - (a : ℚ)) ^ 2 - 4 * (b : ℚ)) := by rw [← hmid]
    _ = _ := by ring

lemma add_eq_T_of_x3_zero {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    {x₁ y₁ x₂ y₂ : ℚ} (h₁ : (curveE a b).Nonsingular x₁ y₁) (h₂ : (curveE a b).Nonsingular x₂ y₂)
    (hx12 : x₁ ≠ x₂) (h3 : ((y₂ - y₁) / (x₂ - x₁)) ^ 2 - (a : ℚ) - x₁ - x₂ = 0) :
    mkP x₁ y₁ h₁ + .some x₂ y₂ h₂ = pointT a b hb hdisc := by
  rw [Point.add_of_X_ne hx12]
  have hax : (curveE a b).addX x₁ x₂ ((curveE a b).slope x₁ x₂ y₁ y₂) = 0 := by
    rw [cSlopeNe a b hx12, cAddX]; exact h3
  have hns := (curveE a b).nonsingular_add h₁ h₂ (fun hc => hx12 hc.1)
  have hns0 : (curveE a b).Nonsingular 0 ((curveE a b).addY x₁ x₂ y₁ ((curveE a b).slope x₁ x₂ y₁ y₂)) := by
    rwa [hax] at hns
  calc Point.some _ _ hns = Point.some 0 _ hns0 := by congr 1
    _ = pointT a b hb hdisc := zeroEqT hb hdisc hns0

def phiFun (a b : ℤ) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    E a b → E' a b
  | .zero => .zero
  | .some x y h =>
    if hx : x = 0 then .zero
    else .some (y ^ 2 / x ^ 2) (y * (x ^ 2 - (b : ℚ)) / x ^ 2)
      (cNS (dpv hb hdisc).1 (dpv hb hdisc).2
        (phi_equation hx ((cEq a b x y).mp h.1)))

@[simp] theorem phiFun_zero (a b : ℤ) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    phiFun a b hb hdisc 0 = 0 := rfl

@[simp] theorem phiFun_pointT (a b : ℤ) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    phiFun a b hb hdisc (pointT a b hb hdisc) = 0 := by simp [phiFun, pointT]; rfl

theorem phiFun_eq_zero_iff {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : E a b) :
    phiFun a b hb hdisc P = 0 ↔ P = 0 ∨ P = pointT a b hb hdisc := by
  cases P with
  | zero => change phiFun a b hb hdisc 0 = 0 ↔ (0 : E a b) = 0 ∨ _; simp
  | some x y h =>
    constructor
    · intro h0
      by_cases hx : x = 0
      · subst hx; exact Or.inr (zeroEqT hb hdisc h)
      · simp [phiFun, hx] at h0
    · rintro (h0 | hT)
      · exact absurd h0 (by simp)
      · rw [hT, phiFun_pointT]

theorem phiFun_neg {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (P : E a b) :
    phiFun a b hb hdisc (-P) = -(phiFun a b hb hdisc P) := by
  cases P with
  | zero => change phiFun a b hb hdisc (-0) = -(phiFun a b hb hdisc 0); simp
  | some x y h =>
    rw [cNeg]
    by_cases hx : x = 0
    · simp only [phiFun, hx, ↓reduceDIte]; exact (neg_zero (G := E' a b)).symm
    · simp only [phiFun, hx, ↓reduceDIte]; rw [cNeg]; congr 1 <;> ring

theorem phiFun_add_pointT {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (P : E a b) :
    phiFun a b hb hdisc (pointT a b hb hdisc + P) = phiFun a b hb hdisc P := by
  cases P with
  | zero => change phiFun a b hb hdisc (pointT a b hb hdisc + 0) = phiFun a b hb hdisc 0; simp
  | some x y h =>
    by_cases hx : x = 0
    · subst hx; rw [zeroEqT hb hdisc h, pointT_add_pointT]; simp
    · rw [pointT_add_some hb hdisc hx h]
      have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
      have hbx : (b : ℚ) / x ≠ 0 := div_ne_zero hbQ hx
      simp only [phiFun, hx, hbx, ↓reduceDIte]
      congr 1
      · field_simp [hbQ, hx]
      · field_simp [hbQ, hx]; ring

def scaleFwd (a b : ℤ) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    E a b → E' (-2 * a) (a ^ 2 - 4 * b)
  | .zero => .zero
  | .some x y h =>
    .some (4 * x) (8 * y)
      (cNS
        (dpv (dpv hb hdisc).1 (dpv hb hdisc).2).1
        (dpv (dpv hb hdisc).1 (dpv hb hdisc).2).2
        (by have heq := (cEq a b x y).mp h.1; push_cast; linear_combination 64 * heq))

def scaleInv (a b : ℤ) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    E' (-2 * a) (a ^ 2 - 4 * b) → E a b
  | .zero => .zero
  | .some X Y h =>
    .some (X / 4) (Y / 8)
      (cNS hb hdisc (by
        have heq := (cEq _ _ X Y).mp h.1
        push_cast at heq; linear_combination (1 / 64 : ℚ) * heq))

lemma scaleInv_scaleFwd {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (P : E a b) :
    scaleInv a b hb hdisc (scaleFwd a b hb hdisc P) = P := by
  cases P with | zero => rfl | some x y h => simp only [scaleFwd, scaleInv]; congr 1 <;> ring

lemma scaleFwd_scaleInv {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (Q : E' (-2 * a) (a ^ 2 - 4 * b)) :
    scaleFwd a b hb hdisc (scaleInv a b hb hdisc Q) = Q := by
  cases Q with | zero => rfl | some X Y h => simp only [scaleFwd, scaleInv]; congr 1 <;> ring

lemma scaleFwd_add {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (P Q : E a b) :
    scaleFwd a b hb hdisc (P + Q) = scaleFwd a b hb hdisc P + scaleFwd a b hb hdisc Q := by
  cases P with
  | zero => change scaleFwd a b hb hdisc (0 + Q) = 0 + scaleFwd a b hb hdisc Q; simp
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => change scaleFwd a b hb hdisc (.some x₁ y₁ h₁ + 0) = scaleFwd a b hb hdisc (.some x₁ y₁ h₁) + 0; simp
    | some x₂ y₂ h₂ =>
      by_cases hx : x₁ = x₂
      · subst hx
        rcases same_x_cases h₁ h₂ with heq | hneg
        · have hy_eq : y₁ = y₂ := (Point.some.inj heq).2
          subst hy_eq
          by_cases hy0 : y₁ = 0
          · subst hy0
            have h1 : mkP x₁ 0 h₁ + .some x₁ 0 h₁ = 0 :=
              Point.add_of_Y_eq rfl (by rw [cNegY]; ring)
            have h2 : scaleFwd a b hb hdisc (.some x₁ 0 h₁) + scaleFwd a b hb hdisc (.some x₁ 0 h₁) = 0 := by
              simp only [scaleFwd]; exact Point.add_of_Y_eq rfl (by rw [cNegY]; ring)
            rw [h1, h2]; rfl
          · have hyn1 : y₁ ≠ (curveE a b).negY x₁ y₁ := by rw [cNegY]; intro hc; exact hy0 (by linarith)
            have hyn2 : 8 * y₁ ≠ (curveE' (-2 * a) (a ^ 2 - 4 * b)).negY (4 * x₁) (8 * y₁) := by
              rw [cNegY]; intro hc; exact hy0 (by linarith)
            rw [Point.add_of_Y_ne hyn1]; simp only [scaleFwd]; rw [Point.add_of_Y_ne hyn2]; congr 1
            · rw [cSlopeSelf a b hy0, cSlopeSelf _ _ (mul_ne_zero (by norm_num) hy0),
                cAddX, cAddX]; push_cast; field_simp [hy0]; ring
            · rw [cSlopeSelf a b hy0, cSlopeSelf _ _ (mul_ne_zero (by norm_num) hy0),
                cAddY, cAddY, cAddX, cAddX]; push_cast; field_simp [hy0]; ring
        · rw [cNeg] at hneg
          have hy_eq : y₁ = -y₂ := (Point.some.inj hneg).2
          subst hy_eq
          have h1 : mkP x₁ (-y₂) h₁ + .some x₁ y₂ h₂ = 0 :=
            Point.add_of_Y_eq rfl (by rw [cNegY])
          have h2 : scaleFwd a b hb hdisc (.some x₁ (-y₂) h₁) + scaleFwd a b hb hdisc (.some x₁ y₂ h₂) = 0 := by
            simp only [scaleFwd]; exact Point.add_of_Y_eq rfl (by rw [cNegY]; ring)
          rw [h1, h2]; rfl
      · have hx4 : 4 * x₁ ≠ 4 * x₂ := fun hc => hx (by linarith)
        have hdx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
        rw [Point.add_of_X_ne hx]; simp only [scaleFwd]; rw [Point.add_of_X_ne hx4]; congr 1
        · rw [cSlopeNe a b hx, cSlopeNe _ _ hx4, cAddX, cAddX]
          push_cast; field_simp [hdx]; ring
        · rw [cSlopeNe a b hx, cSlopeNe _ _ hx4, cAddY, cAddY,
            cAddX, cAddX]; push_cast; field_simp [hdx]; ring

def scaleIso (a b : ℤ) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    E a b ≃+ E' (-2 * a) (a ^ 2 - 4 * b) where
  toFun := scaleFwd a b hb hdisc
  invFun := scaleInv a b hb hdisc
  left_inv := scaleInv_scaleFwd hb hdisc
  right_inv := scaleFwd_scaleInv hb hdisc
  map_add' := scaleFwd_add hb hdisc

def phiHatFun (a b : ℤ) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    E' a b → E a b :=
  fun Q => scaleInv a b hb hdisc
    (phiFun (-2 * a) (a ^ 2 - 4 * b) (dpv hb hdisc).1 (dpv hb hdisc).2 Q)

theorem phiHatFun_some {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    {X Y : ℚ} (hX : X ≠ 0) (h : (curveE' a b).Nonsingular X Y) :
    phiHatFun a b hb hdisc (.some X Y h) =
      .some (Y ^ 2 / (4 * X ^ 2)) (Y * (X ^ 2 - ((a ^ 2 - 4 * b : ℤ) : ℚ)) / (8 * X ^ 2))
        (cNS hb hdisc (by
          have heq := phi_equation hX ((cEq _ _ X Y).mp h.1)
          push_cast at heq ⊢
          linear_combination (1 / 64 : ℚ) * heq)) := by
  simp only [phiHatFun, phiFun, scaleInv, hX, ↓reduceDIte]; congr 1 <;> ring

theorem phiHat_comp_phi {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (P : E a b) :
    phiHatFun a b hb hdisc (phiFun a b hb hdisc P) = P + P := by
  cases P with
  | zero => change phiHatFun a b hb hdisc (phiFun a b hb hdisc 0) = 0 + 0; simp [phiHatFun, phiFun, scaleInv]; rfl
  | some x y h =>
    by_cases hx : x = 0
    · subst hx; rw [zeroEqT hb hdisc h, phiFun_pointT, pointT_add_pointT]; rfl
    · by_cases hy : y = 0
      · subst hy
        change phiHatFun a b hb hdisc (phiFun a b hb hdisc (.some x 0 h)) =
          mkP x 0 h + .some x 0 h
        rw [Point.add_of_Y_eq rfl (by rw [cNegY]; ring)]
        simp only [phiFun, hx, ↓reduceDIte]
        have hX0 : (0 : ℚ) ^ 2 / x ^ 2 = 0 := by ring
        simp only [phiHatFun, phiFun, scaleInv, hX0, ↓reduceDIte]; rfl
      · have hXne : y ^ 2 / x ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
        simp only [phiFun, hx, ↓reduceDIte]
        change phiHatFun a b hb hdisc (.some _ _ _) = mkP x y h + .some x y h
        rw [phiHatFun_some hb hdisc hXne, some_add_self hy h]
        have heq := (cEq a b x y).mp h.1
        congr 1
        · field_simp [hx, hy]
        · push_cast; field_simp [hx, hy]
          have hy4 : y ^ 4 = (x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x) ^ 2 := by
            calc y ^ 4 = (y ^ 2) ^ 2 := by ring
              _ = _ := by rw [heq]
          linear_combination (x ^ 2 - (b : ℚ)) * hy4

lemma phiHat_dual_comp_scaleFwd {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : E a b) :
    phiHatFun (-2 * a) (a ^ 2 - 4 * b) (dpv hb hdisc).1 (dpv hb hdisc).2
      (scaleFwd a b hb hdisc P) = phiFun a b hb hdisc P := by
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hx : x = 0
    · subst hx; simp [scaleFwd, phiHatFun, phiFun, scaleInv]
    · have h4x : 4 * x ≠ 0 := mul_ne_zero (by norm_num) hx
      simp only [scaleFwd, phiFun, hx, ↓reduceDIte]
      rw [phiHatFun_some (dpv hb hdisc).1 (dpv hb hdisc).2 h4x]
      congr 1 <;> (push_cast; field_simp [hx]; ring)

theorem phi_comp_phiHat {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (Q : E' a b) :
    phiFun a b hb hdisc (phiHatFun a b hb hdisc Q) = Q + Q := by
  have h1 := phiHat_comp_phi (dpv hb hdisc).1 (dpv hb hdisc).2 Q
  have h2 : scaleFwd a b hb hdisc (phiHatFun a b hb hdisc Q) =
      phiFun (-2 * a) (a ^ 2 - 4 * b) (dpv hb hdisc).1 (dpv hb hdisc).2 Q :=
    scaleFwd_scaleInv hb hdisc _
  rw [← phiHat_dual_comp_scaleFwd hb hdisc, h2, h1]

/-! ### Part 3: Collinearity and Homomorphism `φ`, `φ̂` -/

theorem chord_product_eq_sq {a b : ℤ} {x₁ y₁ x₂ y₂ : ℚ}
    (h1 : y₁ ^ 2 = x₁ ^ 3 + (a : ℚ) * x₁ ^ 2 + (b : ℚ) * x₁)
    (h2 : y₂ ^ 2 = x₂ ^ 3 + (a : ℚ) * x₂ ^ 2 + (b : ℚ) * x₂) (hx : x₁ ≠ x₂) :
    let lam := (y₂ - y₁) / (x₂ - x₁)
    x₁ * x₂ * (lam ^ 2 - (a : ℚ) - x₁ - x₂) = (y₁ - lam * x₁) ^ 2 := by
  intro lam
  have hdx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hsum : lam * (y₂ + y₁) = x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + (a : ℚ) * (x₁ + x₂) + (b : ℚ) := by
    change ((y₂ - y₁) / (x₂ - x₁)) * (y₂ + y₁) = _; field_simp [hdx]; linear_combination h2 - h1
  have hdiff : y₂ - y₁ = lam * (x₂ - x₁) := by
    change y₂ - y₁ = ((y₂ - y₁) / (x₂ - x₁)) * (x₂ - x₁); field_simp [hdx]
  linear_combination x₁ * hsum - h1 - lam * x₁ * hdiff

lemma chord_vieta_b {a b : ℤ} {x₁ y₁ x₂ y₂ : ℚ}
    (h1 : y₁ ^ 2 = x₁ ^ 3 + (a : ℚ) * x₁ ^ 2 + (b : ℚ) * x₁)
    (h2 : y₂ ^ 2 = x₂ ^ 3 + (a : ℚ) * x₂ ^ 2 + (b : ℚ) * x₂) (hx : x₁ ≠ x₂) :
    let lam := (y₂ - y₁) / (x₂ - x₁)
    let nu := y₁ - lam * x₁
    let x₃ := lam ^ 2 - (a : ℚ) - x₁ - x₂
    (b : ℚ) = x₁ * x₂ + x₂ * x₃ + x₃ * x₁ + 2 * lam * nu := by
  intro lam nu x₃
  have hdx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hsum : lam * (y₂ + y₁) = x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + (a : ℚ) * (x₁ + x₂) + (b : ℚ) := by
    change ((y₂ - y₁) / (x₂ - x₁)) * (y₂ + y₁) = _; field_simp [hdx]; linear_combination h2 - h1
  have hdiff : y₂ - y₁ = lam * (x₂ - x₁) := by
    change y₂ - y₁ = ((y₂ - y₁) / (x₂ - x₁)) * (x₂ - x₁); field_simp [hdx]
  change (b : ℚ) = x₁ * x₂ + x₂ * (lam ^ 2 - (a : ℚ) - x₁ - x₂) +
    (lam ^ 2 - (a : ℚ) - x₁ - x₂) * x₁ + 2 * lam * (y₁ - lam * x₁)
  linear_combination -hsum + lam * hdiff

lemma phi_line_id {b u v w lam nu : ℚ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hb : b = u * v + v * w + w * u + 2 * lam * nu) (hnu2 : nu ^ 2 = u * v * w) :
    (lam * u + nu) * (u ^ 2 - b) / u ^ 2 - -(lam + nu / u + nu / v + nu / w) * (lam + nu / u) ^ 2 =
      lam ^ 3 + lam * (u + v + w) + lam ^ 2 * nu * (1 / u + 1 / v + 1 / w) + nu := by
  have h0 : (lam * u + nu) * (u ^ 2 - b) / u ^ 2 - -(lam + nu / u + nu / v + nu / w) * (lam + nu / u) ^ 2 -
      (lam ^ 3 + lam * (u + v + w) + lam ^ 2 * nu * (1 / u + 1 / v + 1 / w) + nu) =
      (nu * (u * v + v * w + w * u) + lam * (2 * u ^ 2 * (v + w) + u * v * w)) /
        (u ^ 3 * v * w) * (nu ^ 2 - u * v * w) := by rw [hb]; field_simp [hu, hv, hw]; ring
  rw [hnu2, sub_self, mul_zero] at h0; linarith

lemma phi_collinear_id {a b x₁ x₂ x₃ lam nu : ℚ}
    (hx1 : x₁ ≠ 0) (hx2 : x₂ ≠ 0) (hx3 : x₃ ≠ 0)
    (ha : a = lam ^ 2 - x₁ - x₂ - x₃)
    (hb : b = x₁ * x₂ + x₂ * x₃ + x₃ * x₁ + 2 * lam * nu)
    (hnu2 : nu ^ 2 = x₁ * x₂ * x₃) :
    let X₁ := (lam + nu / x₁) ^ 2
    let X₂ := (lam + nu / x₂) ^ 2
    let X₃ := (lam + nu / x₃) ^ 2
    let Y₁ := (lam * x₁ + nu) * (x₁ ^ 2 - b) / x₁ ^ 2
    let Y₂ := (lam * x₂ + nu) * (x₂ ^ 2 - b) / x₂ ^ 2
    let Y₃ := -(lam * x₃ + nu) * (x₃ ^ 2 - b) / x₃ ^ 2
    let Lam := -(lam + nu / x₁ + nu / x₂ + nu / x₃)
    let N := lam ^ 3 + lam * (x₁ + x₂ + x₃) + lam ^ 2 * nu * (1 / x₁ + 1 / x₂ + 1 / x₃) + nu
    (Y₁ - Lam * X₁ = N) ∧ (Y₂ - Lam * X₂ = N) ∧ (-Y₃ - Lam * X₃ = N) ∧
      (Lam ^ 2 + 2 * a - X₁ - X₂ = X₃) := by
  dsimp only
  refine ⟨phi_line_id hx1 hx2 hx3 hb hnu2, ?_, ?_, ?_⟩
  · have h := phi_line_id (b := b) (lam := lam) (nu := nu) hx2 hx1 hx3
      (by linear_combination hb) (by linear_combination hnu2); linear_combination h
  · have h := phi_line_id (b := b) (lam := lam) (nu := nu) hx3 hx1 hx2
      (by linear_combination hb) (by linear_combination hnu2); linear_combination h
  · have h0 : (-(lam + nu / x₁ + nu / x₂ + nu / x₃)) ^ 2 + 2 * a -
        (lam + nu / x₁) ^ 2 - (lam + nu / x₂) ^ 2 - (lam + nu / x₃) ^ 2 =
        2 * (x₁ + x₂ + x₃) / (x₁ * x₂ * x₃) * (nu ^ 2 - x₁ * x₂ * x₃) := by rw [ha]; field_simp [hx1, hx2, hx3]; ring
    rw [hnu2, sub_self, mul_zero] at h0; linarith

lemma phiFun_add_generic {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    {x₁ y₁ x₂ y₂ : ℚ} (h₁ : (curveE a b).Nonsingular x₁ y₁) (h₂ : (curveE a b).Nonsingular x₂ y₂)
    (hx1 : x₁ ≠ 0) (hx2 : x₂ ≠ 0) (hx12 : x₁ ≠ x₂) (hxb : x₁ * x₂ ≠ (b : ℚ))
    (hx3 : ((y₂ - y₁) / (x₂ - x₁)) ^ 2 - (a : ℚ) - x₁ - x₂ ≠ 0) :
    phiFun a b hb hdisc (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) =
      phiFun a b hb hdisc (.some x₁ y₁ h₁) + phiFun a b hb hdisc (.some x₂ y₂ h₂) := by
  set lam := (y₂ - y₁) / (x₂ - x₁); set nu := y₁ - lam * x₁
  set x₃ := lam ^ 2 - (a : ℚ) - x₁ - x₂; set y₃ := -(lam * x₃ + nu)
  have e1 := (cEq a b x₁ y₁).mp h₁.1
  have e2 := (cEq a b x₂ y₂).mp h₂.1
  have hdx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx12)
  have hy1_eq : y₁ = lam * x₁ + nu := by simp only [nu]; ring
  have hy2_eq : y₂ = lam * x₂ + nu := by simp only [nu, lam]; field_simp [hdx]; ring
  have ha_eq : (a : ℚ) = lam ^ 2 - x₁ - x₂ - x₃ := by simp only [x₃]; ring
  have hnu2 : nu ^ 2 = x₁ * x₂ * x₃ := (chord_product_eq_sq e1 e2 hx12).symm
  have hb_eq : (b : ℚ) = x₁ * x₂ + x₂ * x₃ + x₃ * x₁ + 2 * lam * nu := chord_vieta_b e1 e2 hx12
  have hadd_lhs : mkP x₁ y₁ h₁ + .some x₂ y₂ h₂ =
      .some x₃ y₃ (by
        have hns := (curveE a b).nonsingular_add h₁ h₂ (fun hc => hx12 hc.1)
        have hax : (curveE a b).addX x₁ x₂ ((curveE a b).slope x₁ x₂ y₁ y₂) = x₃ := by
          rw [cSlopeNe a b hx12, cAddX]
        have hay : (curveE a b).addY x₁ x₂ y₁ ((curveE a b).slope x₁ x₂ y₁ y₂) = y₃ := by
          rw [cSlopeNe a b hx12, cAddY, cAddX]; simp only [y₃, nu, x₃]; ring
        rwa [hax, hay] at hns) := by
    rw [Point.add_of_X_ne hx12]; congr 1
    · rw [cSlopeNe a b hx12, cAddX]
    · rw [cSlopeNe a b hx12, cAddY, cAddX]; simp only [y₃, nu, x₃]; ring
  rw [hadd_lhs]; simp only [phiFun, hx1, hx2, hx3, ↓reduceDIte]
  have hX12 : y₁ ^ 2 / x₁ ^ 2 ≠ y₂ ^ 2 / x₂ ^ 2 := by
    intro hXeq
    have h1x : y₁ ^ 2 / x₁ ^ 2 = x₁ + (a : ℚ) + (b : ℚ) / x₁ := by field_simp [hx1]; linarith
    have h2x : y₂ ^ 2 / x₂ ^ 2 = x₂ + (a : ℚ) + (b : ℚ) / x₂ := by field_simp [hx2]; linarith
    have hfac : (x₁ - x₂) * (x₁ * x₂ - (b : ℚ)) = 0 := by
      rw [h1x, h2x] at hXeq
      have : (x₁ + (a : ℚ) + (b : ℚ) / x₁) - (x₂ + (a : ℚ) + (b : ℚ) / x₂) = 0 := by linarith
      field_simp [hx1, hx2] at this; linear_combination this
    exact (mul_eq_zero.mp hfac).elim (fun h => hx12 (sub_eq_zero.mp h)) (fun h => hxb (sub_eq_zero.mp h))
  rw [Point.add_of_X_ne hX12]
  obtain ⟨hY1N, hY2N, hY3N, hX3id⟩ := phi_collinear_id hx1 hx2 hx3 ha_eq hb_eq hnu2
  have hX1s : y₁ ^ 2 / x₁ ^ 2 = (lam + nu / x₁) ^ 2 := by rw [hy1_eq]; field_simp [hx1]
  have hX2s : y₂ ^ 2 / x₂ ^ 2 = (lam + nu / x₂) ^ 2 := by rw [hy2_eq]; field_simp [hx2]
  have hX3s : y₃ ^ 2 / x₃ ^ 2 = (lam + nu / x₃) ^ 2 := by simp only [y₃]; field_simp [hx3]
  have hY1s : y₁ * (x₁ ^ 2 - (b : ℚ)) / x₁ ^ 2 = (lam * x₁ + nu) * (x₁ ^ 2 - (b : ℚ)) / x₁ ^ 2 := by rw [hy1_eq]
  have hY2s : y₂ * (x₂ ^ 2 - (b : ℚ)) / x₂ ^ 2 = (lam * x₂ + nu) * (x₂ ^ 2 - (b : ℚ)) / x₂ ^ 2 := by rw [hy2_eq]
  have hY3s : y₃ * (x₃ ^ 2 - (b : ℚ)) / x₃ ^ 2 = -(lam * x₃ + nu) * (x₃ ^ 2 - (b : ℚ)) / x₃ ^ 2 := by simp only [y₃]
  set Lam := -(lam + nu / x₁ + nu / x₂ + nu / x₃)
  have hslope : (curveE' a b).slope (y₁ ^ 2 / x₁ ^ 2) (y₂ ^ 2 / x₂ ^ 2)
      (y₁ * (x₁ ^ 2 - (b : ℚ)) / x₁ ^ 2) (y₂ * (x₂ ^ 2 - (b : ℚ)) / x₂ ^ 2) = Lam := by
    rw [cSlopeNe _ _ hX12, div_eq_iff (sub_ne_zero.mpr (Ne.symm hX12)), hX1s, hX2s, hY1s, hY2s]
    linear_combination hY2N - hY1N
  have haddX : (curveE' a b).addX (y₁ ^ 2 / x₁ ^ 2) (y₂ ^ 2 / x₂ ^ 2) Lam = y₃ ^ 2 / x₃ ^ 2 := by
    rw [cAddX, hX1s, hX2s, hX3s]; push_cast; linear_combination hX3id
  congr 1
  · rw [hslope, haddX]
  · rw [hslope, cAddY, haddX, hX1s, hX3s, hY1s, hY3s]; linear_combination -hY3N + hY1N

theorem phiFun_add {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P Q : E a b) :
    phiFun a b hb hdisc (P + Q) = phiFun a b hb hdisc P + phiFun a b hb hdisc Q := by
  by_cases hP0 : P = 0; · subst hP0; simp
  by_cases hQ0 : Q = 0; · subst hQ0; simp
  by_cases hPT : P = pointT a b hb hdisc; · subst hPT; rw [phiFun_add_pointT, phiFun_pointT, zero_add]
  by_cases hQT : Q = pointT a b hb hdisc; · subst hQT; rw [add_comm, phiFun_add_pointT, phiFun_pointT, add_zero]
  by_cases hPQ : P = -Q; · subst hPQ; rw [neg_add_cancel, phiFun_zero, phiFun_neg, neg_add_cancel]
  by_cases hPeQ : P = Q
  · subst hPeQ; have h2 := phi_comp_phiHat hb hdisc (phiFun a b hb hdisc P)
    rwa [phiHat_comp_phi hb hdisc P] at h2
  by_cases hPQ_T : P + Q = pointT a b hb hdisc
  · have hQ_eq : Q = -(pointT a b hb hdisc + P) :=
      eq_neg_of_add_eq_zero_right (by rw [add_assoc, hPQ_T, pointT_add_pointT])
    rw [hPQ_T, phiFun_pointT, hQ_eq, phiFun_neg, phiFun_add_pointT, add_neg_cancel]
  cases P with
  | zero => exact absurd rfl hP0
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact absurd rfl hQ0
    | some x₂ y₂ h₂ =>
      have hx1 : x₁ ≠ 0 := fun hx => hPT (by subst hx; exact zeroEqT hb hdisc h₁)
      have hx2 : x₂ ≠ 0 := fun hx => hQT (by subst hx; exact zeroEqT hb hdisc h₂)
      have hx12 : x₁ ≠ x₂ := fun hx => by
        subst hx; exact (same_x_cases h₁ h₂).elim hPeQ hPQ
      by_cases hxb : x₁ * x₂ = (b : ℚ)
      · have hx2_eq : x₂ = (b : ℚ) / x₁ := by field_simp [hx1]; linarith
        have hTP := pointT_add_some hb hdisc hx1 h₁
        have h₂' : (curveE a b).Nonsingular ((b : ℚ) / x₁) y₂ := by rwa [← hx2_eq]
        have hQ_same : Point.some (W' := curveE a b) x₂ y₂ h₂ = .some ((b : ℚ) / x₁) y₂ h₂' := by
          congr 1
        rcases same_x_cases h₂' (cNS hb hdisc (by
          have e1 := (cEq a b x₁ y₁).mp h₁.1
          have hsq : (-(b : ℚ) * y₁ / x₁ ^ 2) ^ 2 = (b : ℚ) ^ 2 * y₁ ^ 2 / x₁ ^ 4 := by ring
          rw [hsq, e1]; field_simp [hx1]; ring)) with hpos | hneg
        · have hQ_eq : Point.some (W' := curveE a b) x₂ y₂ h₂ = pointT a b hb hdisc + .some x₁ y₁ h₁ := by
            rw [hQ_same, hpos, ← hTP]
          rw [hQ_eq]
          have hassoc : Point.some (W' := curveE a b) x₁ y₁ h₁ + (pointT a b hb hdisc + .some x₁ y₁ h₁) =
              pointT a b hb hdisc + (.some x₁ y₁ h₁ + .some x₁ y₁ h₁) := by abel
          rw [hassoc, phiFun_add_pointT, phiFun_add_pointT]
          have h2 := phi_comp_phiHat hb hdisc (phiFun a b hb hdisc (.some x₁ y₁ h₁))
          rwa [phiHat_comp_phi hb hdisc _] at h2
        · exfalso; apply hPQ_T
          have hQ_eq : Point.some (W' := curveE a b) x₂ y₂ h₂ = -(pointT a b hb hdisc + .some x₁ y₁ h₁) := by
            rw [hQ_same, hneg, ← hTP]
          rw [hQ_eq, show Point.some (W' := curveE a b) x₁ y₁ h₁ + -(pointT a b hb hdisc + .some x₁ y₁ h₁) =
            -(pointT a b hb hdisc) by abel, pointT_neg]
      · have hx3 : ((y₂ - y₁) / (x₂ - x₁)) ^ 2 - (a : ℚ) - x₁ - x₂ ≠ 0 :=
          fun h3 => hPQ_T (add_eq_T_of_x3_zero hb hdisc h₁ h₂ hx12 h3)
        exact phiFun_add_generic hb hdisc h₁ h₂ hx1 hx2 hx12 hxb hx3

def phiHom (a b : ℤ) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    E a b →+ E' a b where
  toFun := phiFun a b hb hdisc
  map_zero' := phiFun_zero a b hb hdisc
  map_add' := phiFun_add hb hdisc

def phiHatHom (a b : ℤ) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    E' a b →+ E a b :=
  (scaleIso a b hb hdisc).symm.toAddMonoidHom.comp
    (phiHom (-2 * a) (a ^ 2 - 4 * b) (dpv hb hdisc).1 (dpv hb hdisc).2)

@[simp] lemma phiHom_apply (a b : ℤ) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (P : E a b) :
    phiHom a b hb hdisc P = phiFun a b hb hdisc P := rfl

@[simp] lemma phiHatHom_apply (a b : ℤ) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (Q : E' a b) :
    phiHatHom a b hb hdisc Q = phiHatFun a b hb hdisc Q := rfl

/-! ### Part 4: `ℚˣ/(ℚˣ)²` and 2-Descent `α` -/

def sqSubgroup : Subgroup ℚˣ where
  carrier := {u | ∃ v : ℚˣ, v ^ 2 = u}
  mul_mem' := by rintro _ _ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩; exact ⟨v₁ * v₂, mul_pow v₁ v₂ 2⟩
  one_mem' := ⟨1, one_pow 2⟩
  inv_mem' := by rintro _ ⟨v, rfl⟩; exact ⟨v⁻¹, by simp [inv_pow]⟩

abbrev ModSq : Type := ℚˣ ⧸ sqSubgroup

def mkModSq (q : ℚ) (hq : q ≠ 0) : ModSq := QuotientGroup.mk (Units.mk0 q hq)

lemma mkModSq_eq_one_iff {q : ℚ} (hq : q ≠ 0) : mkModSq q hq = 1 ↔ ∃ r : ℚ, r ^ 2 = q := by
  unfold mkModSq; rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨v, hv⟩; exact ⟨(v : ℚ), by simpa using congrArg Units.val hv⟩
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := fun h0 => hq (by subst h0; linarith)
    exact ⟨Units.mk0 r hr0, by ext; simpa using hr⟩

lemma mkModSq_mul {q₁ q₂ : ℚ} (h₁ : q₁ ≠ 0) (h₂ : q₂ ≠ 0) :
    mkModSq (q₁ * q₂) (mul_ne_zero h₁ h₂) = mkModSq q₁ h₁ * mkModSq q₂ h₂ := by
  unfold mkModSq; rw [← QuotientGroup.mk_mul]; congr 1; ext; simp

lemma mkModSq_sq {r : ℚ} (hr : r ≠ 0) : mkModSq (r ^ 2) (pow_ne_zero 2 hr) = 1 :=
  (mkModSq_eq_one_iff _).mpr ⟨r, rfl⟩

lemma modSq_mul_self (u : ModSq) : u * u = 1 := by
  induction u using QuotientGroup.induction_on with
  | H x => rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]; exact ⟨x, sq x⟩

lemma modSq_eq_of_mul_eq_one {u v : ModSq} (h : u * v = 1) : u = v := by
  calc u = u * (v * v) := by rw [modSq_mul_self, mul_one]
    _ = (u * v) * v := (mul_assoc u v v).symm
    _ = v := by rw [h, one_mul]

lemma mkModSq_div {q₁ q₂ : ℚ} (h₁ : q₁ ≠ 0) (h₂ : q₂ ≠ 0) :
    mkModSq (q₁ / q₂) (div_ne_zero h₁ h₂) = mkModSq q₁ h₁ * mkModSq q₂ h₂ := by
  apply modSq_eq_of_mul_eq_one
  rw [← mkModSq_mul, ← mkModSq_mul]
  simpa [show (q₁ / q₂) * (q₁ * q₂) = q₁ ^ 2 by field_simp [h₂]] using mkModSq_sq h₁

def alphaFun (a b : ℤ) (hb : b ≠ 0) : E a b → ModSq
  | .zero => 1
  | .some x _ _ => if hx : x = 0 then mkModSq (b : ℚ) (Int.cast_ne_zero.mpr hb) else mkModSq x hx

@[simp] lemma alphaFun_zero (a b : ℤ) (hb : b ≠ 0) : alphaFun a b hb 0 = 1 := rfl
@[simp] lemma alphaFun_pointT (a b : ℤ) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    alphaFun a b hb (pointT a b hb hdisc) = mkModSq (b : ℚ) (Int.cast_ne_zero.mpr hb) := by
  simp [alphaFun, pointT]

lemma alphaFun_neg {a b : ℤ} (hb : b ≠ 0) (P : E a b) :
    alphaFun a b hb (-P) = alphaFun a b hb P := by
  cases P with
  | zero => change alphaFun a b hb (-0) = alphaFun a b hb 0; simp
  | some x y h => rw [cNeg]; simp [alphaFun]

lemma alphaFun_add_pointT {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (P : E a b) :
    alphaFun a b hb (pointT a b hb hdisc + P) =
      alphaFun a b hb (pointT a b hb hdisc) * alphaFun a b hb P := by
  cases P with
  | zero => change alphaFun a b hb (pointT a b hb hdisc + 0) = alphaFun a b hb (pointT a b hb hdisc) * 1; simp
  | some x y h =>
    by_cases hx : x = 0
    · subst hx; rw [zeroEqT hb hdisc h, pointT_add_pointT, alphaFun_zero, modSq_mul_self]
    · rw [pointT_add_some hb hdisc hx h]
      have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
      simp only [alphaFun, hx, div_ne_zero hbQ hx, ↓reduceDIte]
      exact mkModSq_div hbQ hx

theorem alphaFun_add {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P Q : E a b) :
    alphaFun a b hb (P + Q) = alphaFun a b hb P * alphaFun a b hb Q := by
  by_cases hP0 : P = 0; · subst hP0; simp
  by_cases hQ0 : Q = 0; · subst hQ0; simp
  by_cases hPT : P = pointT a b hb hdisc; · subst hPT; exact alphaFun_add_pointT hb hdisc Q
  by_cases hQT : Q = pointT a b hb hdisc; · subst hQT; rw [add_comm, mul_comm]; exact alphaFun_add_pointT hb hdisc P
  by_cases hPQ : P = -Q; · subst hPQ; rw [neg_add_cancel, alphaFun_zero, alphaFun_neg, modSq_mul_self]
  by_cases hPQ_T : P + Q = pointT a b hb hdisc
  · have hQ_eq : Q = -(pointT a b hb hdisc + P) :=
      eq_neg_of_add_eq_zero_right (by rw [add_assoc, hPQ_T, pointT_add_pointT])
    rw [hPQ_T, hQ_eq, alphaFun_neg, alphaFun_add_pointT hb hdisc]
    calc alphaFun a b hb (pointT a b hb hdisc)
        = (alphaFun a b hb P * alphaFun a b hb P) * alphaFun a b hb (pointT a b hb hdisc) := by
            rw [modSq_mul_self, one_mul]
      _ = _ := by ac_rfl
  cases P with
  | zero => exact absurd rfl hP0
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact absurd rfl hQ0
    | some x₂ y₂ h₂ =>
      have hx1 : x₁ ≠ 0 := fun hx => hPT (by subst hx; exact zeroEqT hb hdisc h₁)
      have hx2 : x₂ ≠ 0 := fun hx => hQT (by subst hx; exact zeroEqT hb hdisc h₂)
      by_cases hx12 : x₁ = x₂
      · subst hx12
        have hy_eq : y₁ = y₂ := by
          rcases same_x_cases h₁ h₂ with h | h
          · exact (Point.some.inj h).2
          · exact absurd h hPQ
        subst hy_eq
        have hy0 : y₁ ≠ 0 := fun h0 => hPQ (by subst h0; rw [cNeg]; simp)
        rw [some_add_self hy0 h₁]
        have hx3ne : (x₁ ^ 2 - (b : ℚ)) ^ 2 / (4 * y₁ ^ 2) ≠ 0 := by
          intro h0; apply hPQ_T; rw [some_add_self hy0 h₁]
          have hxb : x₁ ^ 2 - (b : ℚ) = 0 :=
            sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h0).resolve_right (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0)))
          have hy0' : (x₁ ^ 2 - (b : ℚ)) * (x₁ ^ 4 + 2 * (a : ℚ) * x₁ ^ 3 + 6 * (b : ℚ) * x₁ ^ 2 +
              2 * (a : ℚ) * (b : ℚ) * x₁ + (b : ℚ) ^ 2) / (8 * y₁ ^ 3) = 0 := by rw [hxb]; ring
          unfold pointT; simp only [h0, hy0']
        simp only [alphaFun, hx1, hx3ne, ↓reduceDIte]; rw [modSq_mul_self]
        exact (mkModSq_eq_one_iff hx3ne).mpr ⟨(x₁ ^ 2 - (b : ℚ)) / (2 * y₁), by ring⟩
      · have e1 := (cEq a b x₁ y₁).mp h₁.1
        have e2 := (cEq a b x₂ y₂).mp h₂.1
        rw [Point.add_of_X_ne hx12]
        set lam := (y₂ - y₁) / (x₂ - x₁); set nu := y₁ - lam * x₁
        set x₃ := lam ^ 2 - (a : ℚ) - x₁ - x₂
        have hax : (curveE a b).addX x₁ x₂ ((curveE a b).slope x₁ x₂ y₁ y₂) = x₃ := by
          rw [cSlopeNe a b hx12, cAddX]
        have hx3 : x₃ ≠ 0 := fun h3 => hPQ_T (add_eq_T_of_x3_zero hb hdisc h₁ h₂ hx12 h3)
        have hax_ne : (curveE a b).addX x₁ x₂ ((curveE a b).slope x₁ x₂ y₁ y₂) ≠ 0 := by rwa [hax]
        simp only [alphaFun, hx1, hx2, hax_ne, ↓reduceDIte]
        have h123 : mkModSq x₃ hx3 * (mkModSq x₁ hx1 * mkModSq x₂ hx2) = 1 := by
          rw [← mkModSq_mul, ← mkModSq_mul]
          refine (mkModSq_eq_one_iff _).mpr ⟨nu, ?_⟩
          linear_combination -(chord_product_eq_sq e1 e2 hx12)
        simpa only [hax] using modSq_eq_of_mul_eq_one h123

def alphaHom (a b : ℤ) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    E a b →+ Additive ModSq where
  toFun := fun P => Additive.ofMul (alphaFun a b hb P)
  map_zero' := by simp [alphaFun]
  map_add' := fun P Q => by
    change Additive.ofMul (alphaFun a b hb (P + Q)) = Additive.ofMul (alphaFun a b hb P * alphaFun a b hb Q)
    rw [alphaFun_add hb hdisc]

@[simp] lemma alphaHom_apply (a b : ℤ) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (P : E a b) :
    alphaHom a b hb hdisc P = Additive.ofMul (alphaFun a b hb P) := rfl

/-! ### Part 5: Exactness `ker(α) = range(φ̂)` -/

theorem mem_ker_alpha_iff_mem_range_phiHat {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : E a b) :
    alphaFun a b hb P = 1 ↔ ∃ Q : E' a b, phiHatFun a b hb hdisc Q = P := by
  have hdQ : (a : ℚ) ^ 2 - 4 * (b : ℚ) ≠ 0 := by exact_mod_cast hdisc
  constructor
  · intro hα
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y h =>
      by_cases hx : x = 0
      · subst hx
        have hT := zeroEqT hb hdisc h
        rw [hT, alphaFun_pointT] at hα
        obtain ⟨r, hr⟩ := (mkModSq_eq_one_iff _).mp hα
        set X := (a : ℚ) + 2 * r
        have hXne : X ≠ 0 := fun h0 => hdQ (by
          have ha2 : (a : ℚ) = -2 * r := by dsimp only [X] at h0; linarith
          rw [ha2, ← hr]; ring)
        have hQeq : (0 : ℚ) ^ 2 = X ^ 3 + ((-2 * a : ℤ) : ℚ) * X ^ 2 + ((a ^ 2 - 4 * b : ℤ) : ℚ) * X := by
          push_cast; simp only [X]; rw [← hr]; ring
        refine ⟨.some X 0 (cNS (dpv hb hdisc).1 (dpv hb hdisc).2 hQeq), ?_⟩
        rw [phiHatFun_some hb hdisc hXne, hT]; unfold pointT; congr 1 <;> ring
      · simp only [alphaFun, hx, ↓reduceDIte] at hα
        obtain ⟨w, hw⟩ := (mkModSq_eq_one_iff hx).mp hα
        have hwne : w ≠ 0 := fun h0 => hx (by subst h0; linarith)
        have heq := (cEq a b x y).mp h.1
        have hy2 : y ^ 2 = w ^ 6 + (a : ℚ) * w ^ 4 + (b : ℚ) * w ^ 2 := by rw [heq, ← hw]; ring
        set X := 2 * w ^ 2 + (a : ℚ) + 2 * y / w; set Y := 2 * w * X
        have hXne : X ≠ 0 := fun h0 => hdQ (by
          have hp : X * (2 * w ^ 2 + (a : ℚ) - 2 * y / w) = (a : ℚ) ^ 2 - 4 * (b : ℚ) := by
            have h1 : X * (2 * w ^ 2 + (a : ℚ) - 2 * y / w) = (2 * w ^ 2 + (a : ℚ)) ^ 2 - 4 * y ^ 2 / w ^ 2 := by
              simp only [X]; ring
            rw [h1, hy2]; field_simp [hwne]; ring
          rw [h0, zero_mul] at hp; exact hp.symm)
        have hquad : X ^ 2 - 2 * (a : ℚ) * X + ((a : ℚ) ^ 2 - 4 * (b : ℚ)) = 4 * w ^ 2 * X := by
          have h1 : X ^ 2 - 2 * (a : ℚ) * X + ((a : ℚ) ^ 2 - 4 * (b : ℚ)) - 4 * w ^ 2 * X =
              4 * y ^ 2 / w ^ 2 - 4 * (w ^ 4 + (a : ℚ) * w ^ 2 + (b : ℚ)) := by simp only [X]; ring
          have h2 : 4 * y ^ 2 / w ^ 2 - 4 * (w ^ 4 + (a : ℚ) * w ^ 2 + (b : ℚ)) = 0 := by
            rw [hy2]; field_simp [hwne]; ring
          linarith
        have hQeq : Y ^ 2 = X ^ 3 + ((-2 * a : ℤ) : ℚ) * X ^ 2 + ((a ^ 2 - 4 * b : ℤ) : ℚ) * X := by
          push_cast; simp only [Y]; linear_combination -X * hquad
        refine ⟨.some X Y (cNS (dpv hb hdisc).1 (dpv hb hdisc).2 hQeq), ?_⟩
        rw [phiHatFun_some hb hdisc hXne]; congr 1
        · have h1 : Y ^ 2 / (4 * X ^ 2) = w ^ 2 := by simp only [Y]; field_simp [hXne]; ring
          rw [h1, hw]
        · push_cast
          have hXd : X ^ 2 - ((a : ℚ) ^ 2 - 4 * (b : ℚ)) = 4 * X * y / w := by
            have h1 : X ^ 2 - ((a : ℚ) ^ 2 - 4 * (b : ℚ)) = 2 * X * (X - (2 * w ^ 2 + (a : ℚ))) := by
              linear_combination -hquad
            rw [h1]; simp only [X]; field_simp [hwne]; ring
          rw [hXd]; simp only [Y]; field_simp [hXne, hwne]; ring
  · rintro ⟨Q, rfl⟩
    cases Q with
    | zero => rfl
    | some X Y hQ =>
      by_cases hX : X = 0
      · simp only [phiHatFun, phiFun, scaleInv, hX, ↓reduceDIte]; rfl
      · rw [phiHatFun_some hb hdisc hX hQ]
        by_cases hY : Y = 0
        · subst hY
          have h0 : (0 : ℚ) ^ 2 / (4 * X ^ 2) = 0 := by ring
          simp only [alphaFun, h0, ↓reduceDIte]
          have hQeq := (cEq _ _ X 0).mp hQ.1; push_cast at hQeq
          have hfac : X * ((X - (a : ℚ)) ^ 2 - 4 * (b : ℚ)) = 0 := by linear_combination -hQeq
          exact (mkModSq_eq_one_iff _).mpr ⟨(X - (a : ℚ)) / 2, by have := (mul_eq_zero.mp hfac).resolve_left hX; linarith⟩
        · have hxne : Y ^ 2 / (4 * X ^ 2) ≠ 0 :=
            div_ne_zero (pow_ne_zero 2 hY) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hX))
          simp only [alphaFun, hxne, ↓reduceDIte]
          exact (mkModSq_eq_one_iff hxne).mpr ⟨Y / (2 * X), by ring⟩

theorem alphaHom_ker_eq_phiHatHom_range {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (alphaHom a b hb hdisc).ker = (phiHatHom a b hb hdisc).range := by
  ext P
  simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, alphaHom, AddMonoidHom.coe_mk,
    phiHatHom_apply]
  change Additive.ofMul (alphaFun a b hb P) = Additive.ofMul 1 ↔ _
  rw [Additive.ofMul.apply_eq_iff_eq]
  exact mem_ker_alpha_iff_mem_range_phiHat hb hdisc P

theorem alphaHom_dual_ker_eq_phiHom_range {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (alphaHom (-2 * a) (a ^ 2 - 4 * b) (dpv hb hdisc).1 (dpv hb hdisc).2).ker =
      (phiHom a b hb hdisc).range := by
  rw [alphaHom_ker_eq_phiHatHom_range]
  ext Q; simp only [AddMonoidHom.mem_range, phiHatHom_apply, phiHom_apply]
  constructor
  · rintro ⟨R, rfl⟩; exact ⟨scaleInv a b hb hdisc R, by rw [← phiHat_dual_comp_scaleFwd hb hdisc, scaleFwd_scaleInv hb hdisc]⟩
  · rintro ⟨P, rfl⟩; exact ⟨scaleFwd a b hb hdisc P, phiHat_dual_comp_scaleFwd hb hdisc P⟩

/-! ### Part 6: Divisibility and Weak Mordell-Weil -/

lemma nat_coprime_mul_eq_sq {a b c : ℕ} (hcop : Nat.Coprime a b) (h : a * b = c ^ 2) :
    ∃ m : ℕ, a = m ^ 2 := by
  by_cases ha : a = 0; · exact ⟨0, by simp [ha]⟩
  set m := Nat.gcd a c
  have hm_ne : m ≠ 0 := fun hm0 => ha (Nat.gcd_eq_zero_iff.mp hm0).1
  obtain ⟨a₁, ha₁⟩ := Nat.gcd_dvd_left a c
  obtain ⟨c₁, hc₁⟩ := Nat.gcd_dvd_right a c
  have hcop_ac : Nat.Coprime a₁ c₁ := by
    have h1 := Nat.gcd_mul_left m a₁ c₁; rw [← ha₁, ← hc₁] at h1
    exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hm_ne) (by rw [← h1, mul_one])
  have heq : a₁ * b = m * c₁ ^ 2 := Nat.mul_left_cancel (Nat.pos_of_ne_zero hm_ne) (by
    calc m * (a₁ * b) = (m * a₁) * b := by ring
      _ = c ^ 2 := by rw [← ha₁, h]
      _ = m * (m * c₁ ^ 2) := by rw [hc₁]; ring)
  have ha1_m : a₁ ∣ m := (hcop_ac.pow_right 2).dvd_of_dvd_mul_right ⟨b, by linarith⟩
  have hm_a1 : m ∣ a₁ := (hcop.coprime_dvd_left (Nat.gcd_dvd_left a c)).dvd_of_dvd_mul_right ⟨c₁ ^ 2, by linarith⟩
  exact ⟨m, by rw [ha₁, Nat.dvd_antisymm ha1_m hm_a1]; ring⟩

lemma exists_squarefree_mul_sq (n : ℕ) (hn : n ≠ 0) :
    ∃ d k : ℕ, d ≠ 0 ∧ k ≠ 0 ∧ Squarefree d ∧ n = d * k ^ 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsf : Squarefree n
    · exact ⟨n, 1, hn, one_ne_zero, hsf, by ring⟩
    · simp only [Squarefree, not_forall] at hsf
      obtain ⟨x, ⟨q, hq⟩, hnotu⟩ := hsf
      have hx0 : x ≠ 0 := fun h0 => hn (by subst h0; simpa using hq)
      have hx1 : x ≠ 1 := fun h1 => hnotu (by simp [h1])
      have hq0 : q ≠ 0 := fun h0 => hn (by subst h0; simpa using hq)
      have hx2 : 2 ≤ x := by omega
      have h4 : 4 ≤ x * x := by nlinarith
      have hq_lt : q < n := by rw [hq]; nlinarith [Nat.pos_of_ne_zero hq0]
      obtain ⟨d, k₁, hd0, hk1, hdsf, hqeq⟩ := ih q hq_lt hq0
      exact ⟨d, x * k₁, hd0, mul_ne_zero hx0 hk1, hdsf, by rw [hq, hqeq]; ring⟩

lemma signed_eq_of_natAbs {z : ℤ} {d₀ m : ℕ} (hd0 : d₀ ≠ 0) (habs : z.natAbs = d₀ * m ^ 2) :
    let d : ℤ := if z < 0 then -(d₀ : ℤ) else (d₀ : ℤ)
    d ≠ 0 ∧ d.natAbs = d₀ ∧ z = d * (m : ℤ) ^ 2 := by
  intro d
  refine ⟨by dsimp only [d]; split_ifs <;> omega, by dsimp only [d]; split_ifs <;> simp, ?_⟩
  dsimp only [d]; split_ifs with hneg
  · have h1 : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
    have h2 : -z = (d₀ : ℤ) * (m : ℤ) ^ 2 := by exact_mod_cast h1.symm.trans (by exact_mod_cast habs)
    linarith
  · exact_mod_cast (Int.ofNat_natAbs_of_nonneg (not_lt.mp hneg)).symm.trans (by exact_mod_cast habs)

lemma prod_primeFactors_of_squarefree {d : ℕ} (hd : d ≠ 0) (hsf : Squarefree d) :
    ∏ p ∈ d.primeFactors, p = d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd1 : d = 1; · subst hd1; simp
    set p := d.minFac
    have hp : p.Prime := Nat.minFac_prime hd1
    obtain ⟨q, hq⟩ := Nat.minFac_dvd d
    have hq0 : q ≠ 0 := fun h0 => hd (by subst h0; simpa using hq)
    have hp_not_q : ¬ p ∣ q := fun ⟨r, hr⟩ => hp.ne_one (Nat.isUnit_iff.mp (hsf p ⟨r, by rw [hq, hr]; ring⟩))
    have hq_sf : Squarefree q := fun x hxx => hsf x (dvd_trans hxx ⟨p, by rw [hq]; ring⟩)
    have hq_lt : q < d := by rw [hq]; nlinarith [hp.two_le, Nat.pos_of_ne_zero hq0]
    have hpf : d.primeFactors = insert p q.primeFactors := by
      rw [hq, Nat.primeFactors_mul hp.ne_zero hq0, hp.primeFactors]; ext r; simp
    have hp_nm : p ∉ q.primeFactors := fun h => hp_not_q (Nat.mem_primeFactors.mp h).2.1
    rw [hpf, Finset.prod_insert hp_nm, ih q hq_lt hq0 hq_sf, hq]

theorem rat_point_denom_sq {a b : ℤ} {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x) :
    ∃ t : ℕ, 0 < t ∧ x.den = t ^ 2 ∧ y.den = t ^ 3 := by
  set u := x.num; set v := x.den; set r := y.num; set s := y.den
  have hvQ : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt x.pos)
  have hsQ : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt y.pos)
  rw [← Rat.num_div_den x, ← Rat.num_div_den y] at heq
  have hint : r ^ 2 * (v : ℤ) ^ 3 = (s : ℤ) ^ 2 * (u ^ 3 + a * u ^ 2 * (v : ℤ) + b * u * (v : ℤ) ^ 2) :=
    Int.cast_injective (α := ℚ) (by push_cast; field_simp [hvQ, hsQ] at heq; linarith)
  have hs2_dvd_v3 : s ^ 2 ∣ v ^ 3 := by
    have h1 : s ^ 2 ∣ r.natAbs ^ 2 * v ^ 3 := by
      have := Int.natAbs_dvd_natAbs.mpr (show ((s ^ 2 : ℕ) : ℤ) ∣ r ^ 2 * (v : ℤ) ^ 3 from
        ⟨u ^ 3 + a * u ^ 2 * (v : ℤ) + b * u * (v : ℤ) ^ 2, by push_cast; exact hint⟩)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    exact ((y.reduced.pow_left 2).pow_right 2).symm.dvd_of_dvd_mul_left h1
  have hcop_num_v : Nat.Coprime (u ^ 3 + a * u ^ 2 * (v : ℤ) + b * u * (v : ℤ) ^ 2).natAbs v := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd : Nat.gcd (u ^ 3 + a * u ^ 2 * (v : ℤ) + b * u * (v : ℤ) ^ 2).natAbs v ∣ 1 := by
      set d := Nat.gcd (u ^ 3 + a * u ^ 2 * (v : ℤ) + b * u * (v : ℤ) ^ 2).natAbs v
      have hd1 : (d : ℤ) ∣ u ^ 3 + a * u ^ 2 * (v : ℤ) + b * u * (v : ℤ) ^ 2 :=
        Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      have hd2 : (d : ℤ) ∣ (v : ℤ) := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
      have hdu3 : (d : ℤ) ∣ u ^ 3 := by
        have h1 : u ^ 3 = (u ^ 3 + a * u ^ 2 * (v : ℤ) + b * u * (v : ℤ) ^ 2) -
            (v : ℤ) * (a * u ^ 2 + b * u * (v : ℤ)) := by ring
        rw [h1]; exact dvd_sub hd1 (dvd_mul_of_dvd_left hd2 _)
      have hdu3n : d ∣ u.natAbs ^ 3 := by
        simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdu3
      rw [← (x.reduced.pow_left 3).gcd_eq_one]
      exact Nat.dvd_gcd hdu3n (Nat.gcd_dvd_right _ _)
    exact Nat.eq_one_of_dvd_one hdvd
  have hv3_dvd_s2 : v ^ 3 ∣ s ^ 2 := by
    have h1 : v ^ 3 ∣ s ^ 2 * (u ^ 3 + a * u ^ 2 * (v : ℤ) + b * u * (v : ℤ) ^ 2).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr (show ((v ^ 3 : ℕ) : ℤ) ∣
          (s : ℤ) ^ 2 * (u ^ 3 + a * u ^ 2 * (v : ℤ) + b * u * (v : ℤ) ^ 2) from ⟨r ^ 2, by push_cast; linarith⟩)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    exact (hcop_num_v.pow_right 3).symm.dvd_of_dvd_mul_right h1
  have hs2_eq_v3 : s ^ 2 = v ^ 3 := Nat.dvd_antisymm hs2_dvd_v3 hv3_dvd_s2
  obtain ⟨t, ht⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (show v ^ 2 ∣ s ^ 2 by rw [hs2_eq_v3]; exact ⟨v, by ring⟩)
  have hv_eq : v = t ^ 2 := (Nat.mul_left_cancel (pow_pos x.pos 2) (by
    calc v ^ 2 * t ^ 2 = (v * t) ^ 2 := by ring
      _ = v ^ 2 * v := by rw [← ht, hs2_eq_v3]; ring)).symm
  have hs_eq : s = t ^ 3 := by rw [ht, hv_eq]; ring
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    subst ht0
    have hv0 : v = 0 := by simpa using hv_eq
    exact absurd hv0 (Nat.ne_of_gt x.pos)
  exact ⟨t, ht_pos, hv_eq, hs_eq⟩

theorem exists_squarefree_dvd_b_of_alpha {a b : ℤ} (hb : b ≠ 0) (P : E a b) :
    ∃ d : ℤ, ∃ hd : d ≠ 0, Squarefree d.natAbs ∧ d ∣ b ∧
      alphaFun a b hb P = mkModSq (d : ℚ) (Int.cast_ne_zero.mpr hd) := by
  cases P with
  | zero =>
    refine ⟨1, one_ne_zero, by simp, one_dvd b, ?_⟩
    simp only [Int.cast_one]
    exact ((mkModSq_eq_one_iff one_ne_zero).mpr ⟨1, by ring⟩).symm
  | some x y h =>
    by_cases hx : x = 0
    · obtain ⟨d₀, k, hd0, hk0, hdsf, hbeq⟩ := exists_squarefree_mul_sq b.natAbs (Int.natAbs_ne_zero.mpr hb)
      obtain ⟨hd_ne, hd_abs, hbZ⟩ := signed_eq_of_natAbs hd0 hbeq
      let d : ℤ := if b < 0 then -(d₀ : ℤ) else (d₀ : ℤ)
      refine ⟨d, hd_ne, by rwa [hd_abs], ⟨(k : ℤ) ^ 2, hbZ⟩, ?_⟩
      simp only [alphaFun, hx, ↓reduceDIte]
      have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_ne
      have hbq : (b : ℚ) = (d : ℚ) * (k : ℚ) ^ 2 := by exact_mod_cast hbZ
      calc mkModSq (b : ℚ) (Int.cast_ne_zero.mpr hb)
          = mkModSq ((d : ℚ) * (k : ℚ) ^ 2) (mul_ne_zero hdQ (pow_ne_zero 2 hkQ)) := by congr 1
        _ = mkModSq (d : ℚ) hdQ * mkModSq ((k : ℚ) ^ 2) (pow_ne_zero 2 hkQ) := mkModSq_mul _ _
        _ = mkModSq (d : ℚ) hdQ := by rw [mkModSq_sq hkQ, mul_one]
    · have heq := (cEq a b x y).mp h.1
      obtain ⟨t, ht_pos, hv_eq, hs_eq⟩ := rat_point_denom_sq heq
      set u := x.num; set v := x.den; set r := y.num; set s := y.den
      have hu_ne : u ≠ 0 := Rat.num_ne_zero.mpr hx
      have hvQ : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt x.pos)
      have hsQ : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt y.pos)
      have htQ : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht_pos)
      have hint : r ^ 2 * (v : ℤ) ^ 3 = (s : ℤ) ^ 2 * (u * (u ^ 2 + a * u * (v : ℤ) + b * (v : ℤ) ^ 2)) :=
        Int.cast_injective (α := ℚ) (by
          rw [← Rat.num_div_den x, ← Rat.num_div_den y] at heq
          push_cast; field_simp [hvQ, hsQ] at heq; linarith)
      have hs2_v3 : (s : ℤ) ^ 2 = (v : ℤ) ^ 3 := by exact_mod_cast (show s ^ 2 = v ^ 3 by rw [hs_eq, hv_eq]; ring)
      rw [hs2_v3] at hint
      have hr2_eq : r ^ 2 = u * (u ^ 2 + a * u * (v : ℤ) + b * (v : ℤ) ^ 2) :=
        mul_left_cancel₀ (pow_ne_zero 3 (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt x.pos))) (by linarith)
      set w : ℤ := u ^ 2 + a * u * (v : ℤ) + b * (v : ℤ) ^ 2
      set g : ℕ := Int.gcd u w
      have hg_ne : g ≠ 0 := fun h0 => hu_ne (Int.gcd_eq_zero_iff.mp h0).1
      have hg_u : (g : ℤ) ∣ u := Int.gcd_dvd_left u w
      have hg_w : (g : ℤ) ∣ w := Int.gcd_dvd_right u w
      have hg_bv2 : (g : ℤ) ∣ b * (v : ℤ) ^ 2 := by
        rw [show b * (v : ℤ) ^ 2 = w - u * (u + a * (v : ℤ)) by simp only [w]; ring]
        exact dvd_sub hg_w (dvd_mul_of_dvd_left hg_u _)
      have hg_b : g ∣ b.natAbs := by
        have h1 : g ∣ b.natAbs * v ^ 2 := by
          have := Int.natAbs_dvd_natAbs.mpr hg_bv2; simpa [Int.natAbs_mul, Int.natAbs_pow] using this
        exact ((x.reduced.coprime_dvd_left (Int.natAbs_dvd_natAbs.mpr hg_u)).pow_right 2).dvd_of_dvd_mul_right h1
      obtain ⟨u', hu'⟩ := hg_u; obtain ⟨w', hw'⟩ := hg_w
      have hcop_uw' : Nat.Coprime u'.natAbs w'.natAbs := by
        have h1 : Int.gcd ((g : ℤ) * u') ((g : ℤ) * w') = g * Int.gcd u' w' := by
          simpa [Int.natAbs_natCast] using Int.gcd_mul_left (g : ℤ) u' w'
        rw [← hu', ← hw'] at h1
        have h3 := Nat.mul_left_cancel (Nat.pos_of_ne_zero hg_ne) (show g * Int.gcd u' w' = g * 1 by linarith)
        simpa [Int.gcd, Nat.coprime_iff_gcd_eq_one] using h3
      have hr_sq : r.natAbs ^ 2 = g ^ 2 * (u'.natAbs * w'.natAbs) := by
        have h2 := congrArg Int.natAbs (show r ^ 2 = (g : ℤ) ^ 2 * (u' * w') by rw [hr2_eq, hu', hw']; ring)
        simpa [Int.natAbs_mul, Int.natAbs_pow] using h2
      obtain ⟨r', hr'⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (show g ^ 2 ∣ r.natAbs ^ 2 from ⟨_, hr_sq⟩)
      have huw_sq : u'.natAbs * w'.natAbs = r' ^ 2 :=
        Nat.mul_left_cancel (pow_pos (Nat.pos_of_ne_zero hg_ne) 2) (by rw [← hr_sq, hr']; ring)
      obtain ⟨m, hm⟩ := nat_coprime_mul_eq_sq hcop_uw' huw_sq
      have hm_ne : m ≠ 0 := by
        intro h0
        have hm0 : u'.natAbs = 0 := by simpa [h0] using hm
        exact hu_ne (by rw [hu', Int.natAbs_eq_zero.mp hm0]; ring)
      obtain ⟨d₀, k, hd0, hk0, hdsf, hgeq⟩ := exists_squarefree_mul_sq g hg_ne
      have hu_abs : u.natAbs = d₀ * (k * m) ^ 2 := by
        have h1 := congrArg Int.natAbs hu'; simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
        rw [h1, hgeq, hm]; ring
      obtain ⟨hd_ne, hd_abs, hueq⟩ := signed_eq_of_natAbs hd0 hu_abs
      let d : ℤ := if u < 0 then -(d₀ : ℤ) else (d₀ : ℤ)
      have hd_dvd_b : d ∣ b := Int.natAbs_dvd_natAbs.mp (by rw [hd_abs]; exact dvd_trans ⟨k ^ 2, hgeq⟩ hg_b)
      have hx_rep : x = (d : ℚ) * (((k * m : ℕ) : ℚ) / (t : ℚ)) ^ 2 := by
        have hx_eq : x = (u : ℚ) / (v : ℚ) := (Rat.num_div_den x).symm
        rw [hx_eq, hueq, hv_eq]; dsimp only [d]; push_cast; field_simp [htQ]
      have hkt : ((k * m : ℕ) : ℚ) / (t : ℚ) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (mul_ne_zero hk0 hm_ne)) htQ
      have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_ne
      refine ⟨d, hd_ne, by rwa [hd_abs], hd_dvd_b, ?_⟩
      simp only [alphaFun, hx, ↓reduceDIte]
      calc mkModSq x hx
          = mkModSq ((d : ℚ) * (((k * m : ℕ) : ℚ) / (t : ℚ)) ^ 2) (mul_ne_zero hdQ (pow_ne_zero 2 hkt)) := by congr 1
        _ = mkModSq (d : ℚ) hdQ * mkModSq ((((k * m : ℕ) : ℚ) / (t : ℚ)) ^ 2) (pow_ne_zero 2 hkt) := mkModSq_mul _ _
        _ = mkModSq (d : ℚ) hdQ := by rw [mkModSq_sq hkt, mul_one]

private noncomputable def descentSurj (b : ℤ) :
    Bool × (b.natAbs.primeFactors.powerset) → Additive ModSq :=
  fun ⟨neg, S⟩ =>
    let prodN : ℕ := ∏ p ∈ S.1, p
    have hprod_ne : prodN ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp S.2 hp)).ne_zero
    let d : ℤ := if neg then -(prodN : ℤ) else (prodN : ℤ)
    have hd_ne : d ≠ 0 := by dsimp only [d]; split_ifs <;> omega
    Additive.ofMul (mkModSq (d : ℚ) (Int.cast_ne_zero.mpr hd_ne))

lemma range_alpha_subset_descentSurj {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    ((alphaHom a b hb hdisc).range : Set (Additive ModSq)) ⊆ Set.range (descentSurj b) := by
  rintro _ ⟨P, rfl⟩
  obtain ⟨d, hd_ne, hdsf, hd_dvd, hα⟩ := exists_squarefree_dvd_b_of_alpha hb P
  have hpf_sub : d.natAbs.primeFactors ⊆ b.natAbs.primeFactors :=
    Nat.primeFactors_mono (Int.natAbs_dvd_natAbs.mpr hd_dvd) (Int.natAbs_ne_zero.mpr hb)
  refine ⟨(decide (d < 0), ⟨d.natAbs.primeFactors, Finset.mem_powerset.mpr hpf_sub⟩), ?_⟩
  have hprod := prod_primeFactors_of_squarefree (Int.natAbs_ne_zero.mpr hd_ne) hdsf
  have hd_eq : (if decide (d < 0) then -((∏ p ∈ d.natAbs.primeFactors, p : ℕ) : ℤ)
      else ((∏ p ∈ d.natAbs.primeFactors, p : ℕ) : ℤ)) = d := by
    rw [hprod]
    by_cases hneg : d < 0
    · simp only [hneg, decide_true, ↓reduceIte]
      have h1 : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg); linarith
    · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact Int.ofNat_natAbs_of_nonneg (not_lt.mp hneg)
  simp only [descentSurj, alphaHom_apply]
  rw [hα]; congr 1; simp only [mkModSq, hd_eq]

theorem finite_range_alpha {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Finite (alphaHom a b hb hdisc).range :=
  Set.Finite.to_subtype ((Set.finite_range _).subset (range_alpha_subset_descentSurj hb hdisc))

theorem card_range_alpha_le {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Nat.card (alphaHom a b hb hdisc).range ≤ 2 ^ (b.natAbs.primeFactors.card + 1) := by
  have : Finite (Set.range (descentSurj b)) := Set.finite_range _
  let emb : (alphaHom a b hb hdisc).range → Set.range (descentSurj b) :=
    fun ⟨x, hx⟩ => ⟨x, range_alpha_subset_descentSurj hb hdisc hx⟩
  have hemb : Function.Injective emb := fun ⟨_, _⟩ ⟨_, _⟩ h =>
    Subtype.ext (congrArg (Subtype.val : Set.range (descentSurj b) → _) h)
  have hle1 : Nat.card (alphaHom a b hb hdisc).range ≤ Nat.card (Set.range (descentSurj b)) :=
    Nat.card_le_card_of_injective emb hemb
  have hle2 : Nat.card (Set.range (descentSurj b)) ≤ Nat.card (Bool × (b.natAbs.primeFactors.powerset)) :=
    Nat.card_le_card_of_surjective (Set.rangeFactorization (descentSurj b)) (fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩)
  have hcard : Nat.card (Bool × (b.natAbs.primeFactors.powerset)) = 2 ^ (b.natAbs.primeFactors.card + 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Finset.card_powerset]; ring
  exact le_trans (le_trans hle1 hle2) (le_of_eq hcard)

/-- Abstract Weak Mordell-Weil quotient composition lemma. -/
theorem finite_quotient_two_of_isogeny {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (ψ : B →+ A) (hcomp : ∀ x : A, ψ (φ x) = x + x)
    [Finite (A ⧸ ψ.range)] [Finite (B ⧸ φ.range)] :
    let twoH : AddSubgroup A := (nsmulAddMonoidHom 2 : A →+ A).range
    Finite (A ⧸ twoH) ∧ Nat.card (A ⧸ twoH) ≤ Nat.card (A ⧸ ψ.range) * Nat.card (B ⧸ φ.range) := by
  intro twoH
  have htwo_eq : twoH = (ψ.comp φ).range := by
    ext x; simp only [twoH, AddMonoidHom.mem_range, AddMonoidHom.comp_apply, nsmulAddMonoidHom_apply, two_nsmul]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, by rw [← hy, hcomp]⟩, fun ⟨y, hy⟩ => ⟨y, by rw [← hy, hcomp]⟩⟩
  let s : (A ⧸ ψ.range) → A := fun q => Quotient.out q
  let liftPsi : (B ⧸ φ.range) →+ (A ⧸ twoH) :=
    QuotientAddGroup.lift φ.range ((QuotientAddGroup.mk' twoH).comp ψ) (by
      rintro b ⟨a, rfl⟩
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff, htwo_eq]
      exact ⟨a, rfl⟩)
  let surjMap : (A ⧸ ψ.range) × (B ⧸ φ.range) → (A ⧸ twoH) :=
    fun ⟨qA, qB⟩ => QuotientAddGroup.mk (s qA) + liftPsi qB
  have hsurj : Function.Surjective surjMap := by
    intro z; obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
    let qA : A ⧸ ψ.range := QuotientAddGroup.mk a
    have hdiff : a - s qA ∈ ψ.range := (QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq qA).symm)
    obtain ⟨b, hb⟩ := hdiff
    refine ⟨(qA, QuotientAddGroup.mk b), ?_⟩
    change QuotientAddGroup.mk (s qA) + QuotientAddGroup.mk (ψ b) = QuotientAddGroup.mk a
    rw [← QuotientAddGroup.mk_add, hb, add_sub_cancel]
  have : Finite ((A ⧸ ψ.range) × (B ⧸ φ.range)) := inferInstance
  refine ⟨Finite.of_surjective surjMap hsurj, ?_⟩
  have hle := Nat.card_le_card_of_surjective surjMap hsurj
  rwa [Nat.card_prod] at hle

theorem weak_mordell_weil_finite {a b : ℤ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    let twoE : AddSubgroup (E a b) :=
      (nsmulAddMonoidHom 2 : E a b →+ E a b).range
    Finite (E a b ⧸ twoE) ∧
      Nat.card (E a b ⧸ twoE) ≤
        2 ^ (b.natAbs.primeFactors.card + (a ^ 2 - 4 * b).natAbs.primeFactors.card + 2) := by
  intro twoE
  have hd := dpv hb hdisc
  have e1 : (E a b ⧸ (phiHatHom a b hb hdisc).range) ≃+ (alphaHom a b hb hdisc).range := by
    rw [← alphaHom_ker_eq_phiHatHom_range hb hdisc]; exact QuotientAddGroup.quotientKerEquivRange _
  have e2 : (E' a b ⧸ (phiHom a b hb hdisc).range) ≃+
      (alphaHom (-2 * a) (a ^ 2 - 4 * b) hd.1 hd.2).range := by
    rw [← alphaHom_dual_ker_eq_phiHom_range hb hdisc]; exact QuotientAddGroup.quotientKerEquivRange _
  have := finite_range_alpha hb hdisc
  have := finite_range_alpha hd.1 hd.2
  have : Finite (E a b ⧸ (phiHatHom a b hb hdisc).range) := Finite.of_equiv _ e1.symm.toEquiv
  have : Finite (E' a b ⧸ (phiHom a b hb hdisc).range) := Finite.of_equiv _ e2.symm.toEquiv
  obtain ⟨hfin, hle⟩ := finite_quotient_two_of_isogeny
    (phiHom a b hb hdisc) (phiHatHom a b hb hdisc) (phiHat_comp_phi hb hdisc)
  refine ⟨hfin, ?_⟩
  have hc1 : Nat.card (E a b ⧸ (phiHatHom a b hb hdisc).range) ≤
      2 ^ (b.natAbs.primeFactors.card + 1) := by rw [Nat.card_congr e1.toEquiv]; exact card_range_alpha_le hb hdisc
  have hc2 : Nat.card (E' a b ⧸ (phiHom a b hb hdisc).range) ≤
      2 ^ ((a ^ 2 - 4 * b).natAbs.primeFactors.card + 1) := by
    rw [Nat.card_congr e2.toEquiv]; exact card_range_alpha_le hd.1 hd.2
  exact le_trans (le_trans hle (Nat.mul_le_mul hc1 hc2))
    (le_of_eq (by rw [← pow_add]; congr 1; omega))

end TwoIsogenyDescent
