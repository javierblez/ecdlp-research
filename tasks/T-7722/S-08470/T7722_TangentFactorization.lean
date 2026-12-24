import Mathlib

/-!
# T-7722: Short Weierstrass Tangent-Line Cubic Factorization and Third Intersection Point

Standalone Lean 4 + Mathlib formalization for a generic short Weierstrass curve
`W : y² = x³ + a x + b`, proving:
1. General tangent-line cubic factorization (over any `CommRing R`):
   if `(x, y)` lies on `y² = x³ + a x + b` and on `y = m X + t` with tangent condition
   `m * (2 * y) = 3 * x² + a`, then in `R[X]`:
     `X³ + a X + b - (m X + t)² = (X - x)² * (X - (m² - 2 * x))`.
   Also proves `(X - x)² ∣ tangentPoly a b m t`, vanishing of both `eval x` and
   `(derivative _).eval x`, and the inflection (3-torsion) triple-root corollary `m² = 3 x`.
2. Doubling-slope specialization (over any `Field F` with `(2 : F) ≠ 0` and `y ≠ 0`):
   `m = (3 * x² + a) / (2 * y)`, `t = y - m * x` satisfies `y = m * x + t` and
   `m * (2 * y) = 3 * x² + a`, yielding the explicit doubling cubic factorization.
3. Third intersection point: `(m² - 2 * x, m * (m² - 2 * x) + t)` and its negation
   `(m² - 2 * x, -(m * (m² - 2 * x) + t))` both satisfy `y² = x³ + a x + b` and Mathlib's
   `W.toAffine.Equation`, matching Mathlib's `Affine.slope`, `Affine.addX`, and `Affine.addY`.
-/

namespace ECDLP.T7722

open Polynomial

/-- Generic short Weierstrass curve `y² = x³ + a x + b`. -/
def shortCurve {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

/-- Affine short Weierstrass curve `y² = x³ + a x + b`. -/
def shortAffine {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve.Affine R :=
  (shortCurve a b).toAffine

/-- Tangent-line residual cubic `X³ + a X + b - (m X + t)² ∈ R[X]`. -/
noncomputable def tangentPoly {R : Type*} [CommRing R] (a b m t : R) : R[X] :=
  X ^ 3 + C a * X + C b - (C m * X + C t) ^ 2

/-- Third intersection x-coordinate `m² - 2 x`. -/
def tangentThirdX {R : Type*} [CommRing R] (x m : R) : R :=
  m ^ 2 - 2 * x

/-- Third intersection y-coordinate on the tangent line `m (m² - 2 x) + t`. -/
def tangentThirdLineY {R : Type*} [CommRing R] (x m t : R) : R :=
  m * tangentThirdX x m + t

/-- Doubling tangent slope `m = (3 x² + a) / (2 y)`. -/
def doubleSlope {F : Type*} [Field F] (a x y : F) : F :=
  (3 * x ^ 2 + a) / (2 * y)

/-- Doubling tangent y-intercept `t = y - m x`. -/
def doubleIntercept {F : Type*} [Field F] (a x y : F) : F :=
  y - doubleSlope a x y * x

section GeneralTangent

variable {R : Type*} [CommRing R]

theorem shortAffine_equation_iff (a b x y : R) :
    (shortAffine a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  simp [shortAffine, shortCurve, WeierstrassCurve.Affine.equation_iff]

theorem tangentPoly_eval (a b m t z : R) :
    (tangentPoly a b m t).eval z = z ^ 3 + a * z + b - (m * z + t) ^ 2 := by
  simp [tangentPoly]

theorem tangentPoly_derivative (a b m t : R) :
    Polynomial.derivative (tangentPoly a b m t) =
      C 3 * X ^ 2 + C a - C 2 * C m * (C m * X + C t) := by
  unfold tangentPoly
  simp [Polynomial.derivative_pow]
  ring

theorem tangentPoly_derivative_eval (a b m t z : R) :
    (Polynomial.derivative (tangentPoly a b m t)).eval z =
      3 * z ^ 2 + a - 2 * m * (m * z + t) := by
  rw [tangentPoly_derivative]
  simp

/-- Vieta `X¹` coefficient under the tangent slope condition `m * (2 * y) = 3 * x² + a`. -/
theorem tangent_linear_coeff_eq {a x y m t : R}
    (hl : y = m * x + t)
    (htan : m * (2 * y) = 3 * x ^ 2 + a) :
    a - 2 * m * t = 2 * m ^ 2 * x - 3 * x ^ 2 := by
  linear_combination -htan + 2 * m * hl

/-- Vieta `X⁰` coefficient from the curve equation and tangent slope condition. -/
theorem tangent_const_coeff_eq {a b x y m t : R}
    (hcurve : y ^ 2 = x ^ 3 + a * x + b)
    (hl : y = m * x + t)
    (htan : m * (2 * y) = 3 * x ^ 2 + a) :
    b - t ^ 2 = -(x ^ 2 * (m ^ 2 - 2 * x)) := by
  have hlin := tangent_linear_coeff_eq hl htan
  have he : x ^ 3 + a * x + b = (m * x + t) ^ 2 := by rw [← hl, ← hcurve]
  linear_combination he - x * hlin

/-- (1) General tangent-line cubic factorization over any `CommRing R`:
if `(x, y)` satisfies `y² = x³ + a x + b`, `y = m x + t`, and `m * (2 * y) = 3 * x² + a`, then
`X³ + a X + b - (m X + t)² = (X - x)² * (X - (m² - 2 * x))` in `R[X]`. -/
theorem tangent_cubic_factorization {a b x y m t : R}
    (hcurve : y ^ 2 = x ^ 3 + a * x + b)
    (hl : y = m * x + t)
    (htan : m * (2 * y) = 3 * x ^ 2 + a) :
    tangentPoly a b m t =
      (X - C x) ^ 2 * (X - C (tangentThirdX x m)) := by
  have hlin := tangent_linear_coeff_eq hl htan
  have hconst := tangent_const_coeff_eq hcurve hl htan
  have hC1 : C (a - 2 * m * t) = C (2 * m ^ 2 * x - 3 * x ^ 2) := congrArg C hlin
  have hC0 : C (b - t ^ 2) = C (-(x ^ 2 * (m ^ 2 - 2 * x))) := congrArg C hconst
  unfold tangentPoly tangentThirdX
  simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat] at hC1 hC0 ⊢
  linear_combination hC1 * X + hC0

/-- Divisibility corollary: `(X - C x)²` divides `tangentPoly a b m t`. -/
theorem tangent_double_root_dvd {a b x y m t : R}
    (hcurve : y ^ 2 = x ^ 3 + a * x + b)
    (hl : y = m * x + t)
    (htan : m * (2 * y) = 3 * x ^ 2 + a) :
    (X - C x) ^ 2 ∣ tangentPoly a b m t :=
  ⟨X - C (tangentThirdX x m), tangent_cubic_factorization hcurve hl htan⟩

/-- Double-root vanishing at `x`: both `tangentPoly` and its formal derivative vanish at `x`. -/
theorem tangent_double_root_eval_and_deriv {a b x y m t : R}
    (hcurve : y ^ 2 = x ^ 3 + a * x + b)
    (hl : y = m * x + t)
    (htan : m * (2 * y) = 3 * x ^ 2 + a) :
    (tangentPoly a b m t).eval x = 0 ∧
    (Polynomial.derivative (tangentPoly a b m t)).eval x = 0 := by
  constructor
  · rw [tangentPoly_eval, ← hl, ← hcurve]
    ring
  · rw [tangentPoly_derivative_eval, ← hl]
    linear_combination -htan

/-- (3a) The tangent third intersection point `(m² - 2 x, m (m² - 2 x) + t)` satisfies
`y² = x³ + a x + b`. -/
theorem tangent_third_intersection_on_curve {a b x y m t : R}
    (hcurve : y ^ 2 = x ^ 3 + a * x + b)
    (hl : y = m * x + t)
    (htan : m * (2 * y) = 3 * x ^ 2 + a) :
    (tangentThirdLineY x m t) ^ 2 =
      (tangentThirdX x m) ^ 3 + a * (tangentThirdX x m) + b := by
  have hfac := tangent_cubic_factorization hcurve hl htan
  have hev := congrArg (Polynomial.eval (tangentThirdX x m)) hfac
  rw [tangentPoly_eval] at hev
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, mul_zero] at hev
  unfold tangentThirdLineY
  linear_combination -hev

/-- (3b) Both the third intersection point and its negation satisfy Mathlib's
`(shortAffine a b).Equation`. -/
theorem tangent_third_intersection_equation {a b x y m t : R}
    (hcurve : (shortAffine a b).Equation x y)
    (hl : y = m * x + t)
    (htan : m * (2 * y) = 3 * x ^ 2 + a) :
    (shortAffine a b).Equation (tangentThirdX x m) (tangentThirdLineY x m t) ∧
    (shortAffine a b).Equation (tangentThirdX x m) (-tangentThirdLineY x m t) := by
  simp only [shortAffine_equation_iff] at hcurve ⊢
  have h3 := tangent_third_intersection_on_curve hcurve hl htan
  refine ⟨h3, ?_⟩
  simpa [neg_sq] using h3

/-- Inflection (flex / 3-torsion) corollary: when `m² = 3 x`, the tangent cubic factors as
`(X - C x)³`. -/
theorem tangent_flex_triple_root {a b x y m t : R}
    (hcurve : y ^ 2 = x ^ 3 + a * x + b)
    (hl : y = m * x + t)
    (htan : m * (2 * y) = 3 * x ^ 2 + a)
    (hflex : m ^ 2 = 3 * x) :
    tangentPoly a b m t = (X - C x) ^ 3 := by
  rw [tangent_cubic_factorization hcurve hl htan]
  have hx : tangentThirdX x m = x := by
    unfold tangentThirdX
    linear_combination hflex
  rw [hx]
  ring

end GeneralTangent

section DoublingSpecialization

variable {F : Type*} [Field F]

/-- (2a) Under `(2 : F) ≠ 0` and `y ≠ 0`, the doubling tangent line `m = (3 x² + a)/(2 y)`,
`t = y - m x` passes through `(x, y)` and satisfies the tangent condition `m * (2 y) = 3 x² + a`. -/
theorem double_tangent_conditions {a x y : F} (h2 : (2 : F) ≠ 0) (hy : y ≠ 0) :
    y = doubleSlope a x y * x + doubleIntercept a x y ∧
    doubleSlope a x y * (2 * y) = 3 * x ^ 2 + a := by
  have h2y : (2 : F) * y ≠ 0 := mul_ne_zero h2 hy
  refine ⟨?_, ?_⟩
  · unfold doubleIntercept
    ring
  · unfold doubleSlope
    field_simp [h2y]

/-- (2b) Doubling-slope specialization of the tangent-line cubic factorization. -/
theorem double_tangent_cubic_factorization {a b x y : F}
    (h2 : (2 : F) ≠ 0) (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 + a * x + b) :
    let m := doubleSlope a x y
    let t := doubleIntercept a x y
    tangentPoly a b m t = (X - C x) ^ 2 * (X - C (m ^ 2 - 2 * x)) := by
  obtain ⟨hl, htan⟩ := double_tangent_conditions (a := a) (x := x) h2 hy
  simpa [tangentThirdX] using tangent_cubic_factorization hcurve hl htan

/-- (3c) Under the doubling-slope specialization, the third intersection point
`(m² - 2 x, m (m² - 2 x) + t)` and its negation both lie on `W.toAffine.Equation`. -/
theorem double_tangent_third_intersection_equation {a b x y : F}
    (h2 : (2 : F) ≠ 0) (hy : y ≠ 0)
    (hcurve : (shortAffine a b).Equation x y) :
    let m := doubleSlope a x y
    let t := doubleIntercept a x y
    (shortAffine a b).Equation (m ^ 2 - 2 * x) (m * (m ^ 2 - 2 * x) + t) ∧
    (shortAffine a b).Equation (m ^ 2 - 2 * x) (-(m * (m ^ 2 - 2 * x) + t)) := by
  obtain ⟨hl, htan⟩ := double_tangent_conditions (a := a) (x := x) h2 hy
  simpa [tangentThirdX, tangentThirdLineY] using
    tangent_third_intersection_equation hcurve hl htan

end DoublingSpecialization

section MathlibDoublingBridge

variable {F : Type*} [Field F] [DecidableEq F]

/-- Bonus bridge to Mathlib: `WeierstrassCurve.Affine.slope`, `addX`, and `addY` at `(x, y)`
with `y ≠ 0` and `(2 : F) ≠ 0` agree with `doubleSlope`, `tangentThirdX`, and `-tangentThirdLineY`. -/
theorem shortAffine_double_matches_tangent {a b x y : F} (h2 : (2 : F) ≠ 0) (hy : y ≠ 0) :
    let m := doubleSlope a x y
    let t := doubleIntercept a x y
    (shortAffine a b).slope x x y y = m ∧
    (shortAffine a b).addX x x ((shortAffine a b).slope x x y y) = tangentThirdX x m ∧
    (shortAffine a b).addY x x y ((shortAffine a b).slope x x y y) =
      -tangentThirdLineY x m t := by
  have h2y : (2 : F) * y ≠ 0 := mul_ne_zero h2 hy
  have hy_neg : y ≠ -y := by
    intro heq
    have : (2 : F) * y = 0 := by linear_combination heq
    exact h2y this
  have hslope : (shortAffine a b).slope x x y y = doubleSlope a x y := by
    simp only [WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY,
      shortAffine, shortCurve, ↓reduceIte, zero_mul, sub_zero, hy_neg, doubleSlope]
    have hsub : y - -y = 2 * y := by ring
    rw [hsub]
    field_simp [h2y]
    ring
  refine ⟨hslope, ?_, ?_⟩
  · rw [hslope]
    simp only [shortAffine, shortCurve, WeierstrassCurve.Affine.addX, tangentThirdX]
    ring
  · rw [hslope]
    simp only [shortAffine, shortCurve, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.addX, tangentThirdLineY, tangentThirdX, doubleIntercept]
    ring

end MathlibDoublingBridge

end ECDLP.T7722
