import Mathlib

/-!
# T-7720: Short Weierstrass Chord Line Factorization & Mathlib Affine Addition Identification

Standalone Lean 4 + Mathlib formalization proving for a generic short Weierstrass curve
`W : y² = x³ + a x + b`:
1. General line-lifted chord cubic factorization: if `(u, y₁)` and `(v, y₂)` with `u ≠ v`
   lie on both the curve `y² = x³ + a x + b` and a line `y = m x + t`, then in `R[X]`:
     `X³ + a X + b - (m X + t)² = (X - u) (X - v) (X - (m² - u - v))`.
2. Secant-slope specialization: `m = (y₂ - y₁) / (v - u)`, `t = y₁ - m u` satisfies
   `y₁ = m u + t` and `y₂ = m v + t`, yielding the secant chord cubic factorization.
3. Third intersection point: `(m² - u - v, m (m² - u - v) + t)` and its reflection
   `(m² - u - v, -(m (m² - u - v) + t))` both satisfy `y² = x³ + a x + b` and Mathlib's
   `W.toAffine.Equation`.
4. Exact identification with Mathlib's `WeierstrassCurve.Affine.slope`,
   `WeierstrassCurve.Affine.addX`, `WeierstrassCurve.Affine.addY`, and `Point.add`.
5. Bonus tangent-line (doubling) cubic factorization `(X - u)² (X - (m² - 2 u))` and
   identification with `W.toAffine.slope u u y₁ y₁`, `addX`, and `addY`.
-/

namespace ECDLP.T7720

open Polynomial

/-- Generic short Weierstrass curve `y² = x³ + a x + b` as a Mathlib `WeierstrassCurve`. -/
def shortCurve {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

/-- The affine short Weierstrass curve `y² = x³ + a x + b`. -/
def shortAffine {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve.Affine R :=
  (shortCurve a b).toAffine

/-- The chord residual polynomial `X³ + a X + b - (m X + t)² ∈ R[X]`. -/
noncomputable def chordPoly {R : Type*} [CommRing R] (a b m t : R) : R[X] :=
  X ^ 3 + C a * X + C b - (C m * X + C t) ^ 2

/-- Third x-coordinate `x₃ = m² - u - v`. -/
def thirdX {R : Type*} [CommRing R] (u v m : R) : R :=
  m ^ 2 - u - v

/-- Third y-coordinate on the chord line `y₃_line = m * (m² - u - v) + t`. -/
def thirdLineY {R : Type*} [CommRing R] (u v m t : R) : R :=
  m * thirdX u v m + t

/-- Secant slope `m = (y₂ - y₁) / (v - u)` over a field. -/
def secantSlope {F : Type*} [Field F] (u y₁ v y₂ : F) : F :=
  (y₂ - y₁) / (v - u)

/-- Secant y-intercept `t = y₁ - m * u` over a field. -/
def secantIntercept {F : Type*} [Field F] (u y₁ v y₂ : F) : F :=
  y₁ - secantSlope u y₁ v y₂ * u

section CurveEquation

variable {R : Type*} [CommRing R]

theorem shortAffine_equation_iff (a b x y : R) :
    (shortAffine a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  simp [shortAffine, shortCurve, WeierstrassCurve.Affine.equation_iff]

theorem shortAffine_negY (a b x y : R) :
    (shortAffine a b).negY x y = -y := by
  simp [shortAffine, shortCurve, WeierstrassCurve.Affine.negY]

theorem shortAffine_addX_eq (a b u v m : R) :
    (shortAffine a b).addX u v m = thirdX u v m := by
  simp [shortAffine, shortCurve, WeierstrassCurve.Affine.addX, thirdX]

theorem shortAffine_addY_eq_neg_line (a b u v y₁ m t : R) (ht : y₁ = m * u + t) :
    (shortAffine a b).addY u v y₁ m = -thirdLineY u v m t := by
  simp only [shortAffine, shortCurve, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, thirdLineY, thirdX]
  rw [ht]
  ring

/-- Evaluation of the chord polynomial at any `x : R`. -/
theorem chordPoly_eval (a b m t x : R) :
    (chordPoly a b m t).eval x = x ^ 3 + a * x + b - (m * x + t) ^ 2 := by
  simp [chordPoly]

/-- Bonus: tangent-line (doubling) chord cubic factorization when `y₁² = u³ + a u + b`,
`y₁ = m u + t`, and `2 y₁ m = 3 u² + a`:
`X³ + a X + b - (m X + t)² = (X - u)² (X - (m² - 2 u))`. -/
theorem tangent_cubic_factorization {a b u y₁ m t : R}
    (h1 : y₁ ^ 2 = u ^ 3 + a * u + b)
    (hl1 : y₁ = m * u + t)
    (htan : 2 * y₁ * m = 3 * u ^ 2 + a) :
    chordPoly a b m t =
      (X - C u) ^ 2 * (X - C (m ^ 2 - 2 * u)) := by
  have hlin : a - 2 * m * t = 2 * m ^ 2 * u - 3 * u ^ 2 := by
    linear_combination -htan + 2 * m * hl1
  have hconst : b - t ^ 2 = -(u ^ 2 * (m ^ 2 - 2 * u)) := by
    have he1 : u ^ 3 + a * u + b = (m * u + t) ^ 2 := by rw [← hl1, ← h1]
    linear_combination he1 - u * hlin
  have hC1 : C (a - 2 * m * t) = C (2 * m ^ 2 * u - 3 * u ^ 2) := congrArg C hlin
  have hC0 : C (b - t ^ 2) = C (-(u ^ 2 * (m ^ 2 - 2 * u))) := congrArg C hconst
  unfold chordPoly
  simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat] at hC1 hC0 ⊢
  linear_combination hC1 * X + hC0

/-- Bonus: tangent third intersection point `(m² - 2 u, m (m² - 2 u) + t)` lies on the curve. -/
theorem tangent_third_intersection_on_curve {a b u y₁ m t : R}
    (h1 : y₁ ^ 2 = u ^ 3 + a * u + b)
    (hl1 : y₁ = m * u + t)
    (htan : 2 * y₁ * m = 3 * u ^ 2 + a) :
    (m * (m ^ 2 - 2 * u) + t) ^ 2 =
      (m ^ 2 - 2 * u) ^ 3 + a * (m ^ 2 - 2 * u) + b := by
  have hfac := tangent_cubic_factorization h1 hl1 htan
  have hev := congrArg (Polynomial.eval (m ^ 2 - 2 * u)) hfac
  rw [chordPoly_eval] at hev
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, mul_zero] at hev
  linear_combination -hev

end CurveEquation

section ChordFactorization

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Coefficient-level Vieta relation for `X¹`: from two distinct curve points `(u, y₁), (v, y₂)`
on the line `y = m x + t`, `a - 2 m t = m² (u + v) - (u² + u v + v²)`. -/
theorem chord_linear_coeff_eq {a b u y₁ v y₂ m t : R}
    (h1 : y₁ ^ 2 = u ^ 3 + a * u + b)
    (h2 : y₂ ^ 2 = v ^ 3 + a * v + b)
    (hl1 : y₁ = m * u + t)
    (hl2 : y₂ = m * v + t)
    (huv : u ≠ v) :
    a - 2 * m * t = m ^ 2 * (u + v) - (u ^ 2 + u * v + v ^ 2) := by
  have hsub : u - v ≠ 0 := sub_ne_zero.mpr huv
  have hdiff : (u - v) * (a - 2 * m * t) =
      (u - v) * (m ^ 2 * (u + v) - (u ^ 2 + u * v + v ^ 2)) := by
    have he1 : u ^ 3 + a * u + b = (m * u + t) ^ 2 := by rw [← hl1, ← h1]
    have he2 : v ^ 3 + a * v + b = (m * v + t) ^ 2 := by rw [← hl2, ← h2]
    linear_combination he1 - he2
  exact mul_left_cancel₀ hsub hdiff

/-- Coefficient-level Vieta relation for `X⁰`: `b - t² = -u v (m² - u - v)`. -/
theorem chord_const_coeff_eq {a b u y₁ v y₂ m t : R}
    (h1 : y₁ ^ 2 = u ^ 3 + a * u + b)
    (h2 : y₂ ^ 2 = v ^ 3 + a * v + b)
    (hl1 : y₁ = m * u + t)
    (hl2 : y₂ = m * v + t)
    (huv : u ≠ v) :
    b - t ^ 2 = -(u * v * (m ^ 2 - u - v)) := by
  have hlin := chord_linear_coeff_eq h1 h2 hl1 hl2 huv
  have he1 : u ^ 3 + a * u + b = (m * u + t) ^ 2 := by rw [← hl1, ← h1]
  linear_combination he1 - u * hlin

/-- (1) General chord-line cubic factorization over any integral domain `R`:
if `(u, y₁)` and `(v, y₂)` with `u ≠ v` lie on both `y² = x³ + a x + b` and `y = m x + t`, then
`X³ + a X + b - (m X + t)² = (X - u) (X - v) (X - (m² - u - v))` in `R[X]`. -/
theorem chord_cubic_factorization {a b u y₁ v y₂ m t : R}
    (h1 : y₁ ^ 2 = u ^ 3 + a * u + b)
    (h2 : y₂ ^ 2 = v ^ 3 + a * v + b)
    (hl1 : y₁ = m * u + t)
    (hl2 : y₂ = m * v + t)
    (huv : u ≠ v) :
    chordPoly a b m t =
      (X - C u) * (X - C v) * (X - C (thirdX u v m)) := by
  have hlin := chord_linear_coeff_eq h1 h2 hl1 hl2 huv
  have hconst := chord_const_coeff_eq h1 h2 hl1 hl2 huv
  have hC1 : C (a - 2 * m * t) = C (m ^ 2 * (u + v) - (u ^ 2 + u * v + v ^ 2)) :=
    congrArg C hlin
  have hC0 : C (b - t ^ 2) = C (-(u * v * (m ^ 2 - u - v))) :=
    congrArg C hconst
  unfold chordPoly thirdX
  simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat] at hC1 hC0 ⊢
  linear_combination hC1 * X + hC0

/-- (3a) The third intersection point `(m² - u - v, m (m² - u - v) + t)` satisfies
`y² = x³ + a x + b`. -/
theorem third_intersection_on_curve {a b u y₁ v y₂ m t : R}
    (h1 : y₁ ^ 2 = u ^ 3 + a * u + b)
    (h2 : y₂ ^ 2 = v ^ 3 + a * v + b)
    (hl1 : y₁ = m * u + t)
    (hl2 : y₂ = m * v + t)
    (huv : u ≠ v) :
    (thirdLineY u v m t) ^ 2 =
      (thirdX u v m) ^ 3 + a * (thirdX u v m) + b := by
  have hfac := chord_cubic_factorization h1 h2 hl1 hl2 huv
  have hev := congrArg (Polynomial.eval (thirdX u v m)) hfac
  rw [chordPoly_eval] at hev
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero] at hev
  unfold thirdLineY
  linear_combination -hev

/-- (3b) Both the third intersection point and its negation satisfy Mathlib's
`(shortAffine a b).Equation`. -/
theorem third_intersection_equation {a b u y₁ v y₂ m t : R}
    (h1 : (shortAffine a b).Equation u y₁)
    (h2 : (shortAffine a b).Equation v y₂)
    (hl1 : y₁ = m * u + t)
    (hl2 : y₂ = m * v + t)
    (huv : u ≠ v) :
    (shortAffine a b).Equation (thirdX u v m) (thirdLineY u v m t) ∧
    (shortAffine a b).Equation (thirdX u v m) (-thirdLineY u v m t) := by
  simp only [shortAffine_equation_iff] at h1 h2 ⊢
  have h3 := third_intersection_on_curve h1 h2 hl1 hl2 huv
  refine ⟨h3, ?_⟩
  simpa [neg_sq] using h3

end ChordFactorization

section SecantSpecialization

variable {F : Type*} [Field F]

/-- (2a) The secant line with `m = (y₂ - y₁) / (v - u)` and `t = y₁ - m u` passes through
both `(u, y₁)` and `(v, y₂)`. -/
theorem secant_line_passes_both {u y₁ v y₂ : F} (huv : u ≠ v) :
    y₁ = secantSlope u y₁ v y₂ * u + secantIntercept u y₁ v y₂ ∧
    y₂ = secantSlope u y₁ v y₂ * v + secantIntercept u y₁ v y₂ := by
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
  refine ⟨?_, ?_⟩
  · unfold secantIntercept
    ring
  · unfold secantIntercept secantSlope
    field_simp [hvu]
    ring

/-- (2b) Secant-slope specialization of the chord cubic factorization. -/
theorem secant_chord_cubic_factorization {a b u y₁ v y₂ : F}
    (h1 : y₁ ^ 2 = u ^ 3 + a * u + b)
    (h2 : y₂ ^ 2 = v ^ 3 + a * v + b)
    (huv : u ≠ v) :
    chordPoly a b (secantSlope u y₁ v y₂) (secantIntercept u y₁ v y₂) =
      (X - C u) * (X - C v) * (X - C (thirdX u v (secantSlope u y₁ v y₂))) := by
  obtain ⟨hl1, hl2⟩ := secant_line_passes_both (y₁ := y₁) (y₂ := y₂) huv
  exact chord_cubic_factorization h1 h2 hl1 hl2 huv

/-- (3c) Secant third intersection point lies on `W.toAffine.Equation` (both line point and
its negation). -/
theorem secant_third_intersection_equation {a b u y₁ v y₂ : F}
    (h1 : (shortAffine a b).Equation u y₁)
    (h2 : (shortAffine a b).Equation v y₂)
    (huv : u ≠ v) :
    let m := secantSlope u y₁ v y₂
    let t := secantIntercept u y₁ v y₂
    (shortAffine a b).Equation (thirdX u v m) (thirdLineY u v m t) ∧
    (shortAffine a b).Equation (thirdX u v m) (-thirdLineY u v m t) := by
  obtain ⟨hl1, hl2⟩ := secant_line_passes_both (y₁ := y₁) (y₂ := y₂) huv
  exact third_intersection_equation h1 h2 hl1 hl2 huv

end SecantSpecialization

section MathlibIdentification

variable {F : Type*} [Field F] [DecidableEq F]

/-- (4a) Mathlib's `WeierstrassCurve.Affine.slope` for distinct x-coordinates equals
`secantSlope u y₁ v y₂ = (y₂ - y₁) / (v - u)`. -/
theorem shortAffine_slope_eq_secantSlope {a b u y₁ v y₂ : F} (huv : u ≠ v) :
    (shortAffine a b).slope u v y₁ y₂ = secantSlope u y₁ v y₂ := by
  have h1 : u - v ≠ 0 := sub_ne_zero.mpr huv
  have h2 : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
  simp only [WeierstrassCurve.Affine.slope, huv, ↓reduceIte, secantSlope]
  field_simp [h1, h2]
  ring

/-- (4b) Mathlib's `WeierstrassCurve.Affine.addX` using `W.toAffine.slope` equals the third
chord root `m² - u - v`. -/
theorem shortAffine_addX_eq_thirdX {a b u y₁ v y₂ : F} (huv : u ≠ v) :
    (shortAffine a b).addX u v ((shortAffine a b).slope u v y₁ y₂) =
      (secantSlope u y₁ v y₂) ^ 2 - u - v := by
  rw [shortAffine_slope_eq_secantSlope huv, shortAffine_addX_eq]
  rfl

/-- (4c) Mathlib's `WeierstrassCurve.Affine.addY` using `W.toAffine.slope` equals the negated
third chord line coordinate `-(m * (m² - u - v) + t)`. -/
theorem shortAffine_addY_eq_neg_thirdLineY {a b u y₁ v y₂ : F} (huv : u ≠ v) :
    (shortAffine a b).addY u v y₁ ((shortAffine a b).slope u v y₁ y₂) =
      -(secantSlope u y₁ v y₂ * ((secantSlope u y₁ v y₂) ^ 2 - u - v) +
        secantIntercept u y₁ v y₂) := by
  rw [shortAffine_slope_eq_secantSlope huv]
  have hl1 : y₁ = secantSlope u y₁ v y₂ * u + secantIntercept u y₁ v y₂ :=
    (secant_line_passes_both huv).1
  simpa [thirdLineY, thirdX] using shortAffine_addY_eq_neg_line a b u v y₁
    (secantSlope u y₁ v y₂) (secantIntercept u y₁ v y₂) hl1

/-- (4d) Full identification of Mathlib's affine group addition `Point.add` for distinct-x
points with the third-root / negated-chord-line formulas. -/
theorem shortAffine_point_add_eq {a b u y₁ v y₂ : F}
    (h1 : (shortAffine a b).Nonsingular u y₁)
    (h2 : (shortAffine a b).Nonsingular v y₂)
    (huv : u ≠ v) :
    let m := secantSlope u y₁ v y₂
    let t := secantIntercept u y₁ v y₂
    (WeierstrassCurve.Affine.Point.some (W' := shortAffine a b) u y₁ h1 +
        WeierstrassCurve.Affine.Point.some (W' := shortAffine a b) v y₂ h2) =
      WeierstrassCurve.Affine.Point.some (W' := shortAffine a b)
        (m ^ 2 - u - v)
        (-(m * (m ^ 2 - u - v) + t))
        (by
          have hns := (shortAffine a b).nonsingular_add h1 h2 (fun h => huv h.1)
          rwa [shortAffine_addX_eq_thirdX huv, shortAffine_addY_eq_neg_thirdLineY huv] at hns) := by
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne (W := shortAffine a b)
    (h₁ := h1) (h₂ := h2) huv
  rw [hadd]
  congr 1
  · exact shortAffine_addX_eq_thirdX huv
  · exact shortAffine_addY_eq_neg_thirdLineY huv

/-- (5) Bonus: Mathlib's `slope`, `addX`, `addY` for doubling (`u = v`, `y₁ = y₂ ≠ 0`, `2 ≠ 0`)
equal `m = (3 u² + a) / (2 y₁)`, `m² - 2 u`, and `-(m (m² - 2 u) + (y₁ - m u))`. -/
theorem shortAffine_double_slope_addX_addY {a b u y₁ : F} (hy : (2 : F) * y₁ ≠ 0) :
    let m := (3 * u ^ 2 + a) / (2 * y₁)
    let t := y₁ - m * u
    (shortAffine a b).slope u u y₁ y₁ = m ∧
    (shortAffine a b).addX u u ((shortAffine a b).slope u u y₁ y₁) = m ^ 2 - 2 * u ∧
    (shortAffine a b).addY u u y₁ ((shortAffine a b).slope u u y₁ y₁) =
      -(m * (m ^ 2 - 2 * u) + t) := by
  have hy_neg : y₁ ≠ -y₁ := by
    intro heq
    apply hy
    linear_combination heq
  have hslope : (shortAffine a b).slope u u y₁ y₁ = (3 * u ^ 2 + a) / (2 * y₁) := by
    simp only [WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY,
      shortAffine, shortCurve, ↓reduceIte, zero_mul, sub_zero, hy_neg]
    have h2 : y₁ - -y₁ = 2 * y₁ := by ring
    rw [h2]
    field_simp [hy]
    ring
  refine ⟨hslope, ?_, ?_⟩
  · rw [hslope, shortAffine_addX_eq]
    unfold thirdX
    ring
  · rw [hslope]
    have hl1 : y₁ = (3 * u ^ 2 + a) / (2 * y₁) * u + (y₁ - (3 * u ^ 2 + a) / (2 * y₁) * u) := by
      ring
    have h := shortAffine_addY_eq_neg_line a b u u y₁
      ((3 * u ^ 2 + a) / (2 * y₁)) (y₁ - (3 * u ^ 2 + a) / (2 * y₁) * u) hl1
    rw [h]
    unfold thirdLineY thirdX
    ring

end MathlibIdentification

end ECDLP.T7720
