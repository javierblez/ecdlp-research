import Mathlib

/-!
# T-7815: Montgomery Curves, Weierstrass Isomorphism, x-Only Doubling, and Differential Addition

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or syntax extensions) directly on Mathlib
`WeierstrassCurve.Affine.Point` over any field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`:

1. **Montgomery models & exact discriminants**:
   - `montCurve A`: `y² = x³ + A x² + x` with `Δ = 16 (A² - 4)`.
   - `montCurveAB A B`: `v² = u³ + (A/B) u² + (1/B²) u` (the exact `WeierstrassCurve.Affine`
     model of `B y² = x³ + A x² + x` under `(u, v) = (x/B, y/B)`) with `Δ = 16 (A² - 4) / B⁶`.
   - `montABToShortEquiv` & `montToShortEquiv`: explicit `AddEquiv` group isomorphisms
     directly on Mathlib `WeierstrassCurve.Affine.Point` to the short Weierstrass curve
     `Y² = X³ + a X + b` with `a = (3 - A²)/(3 B²)`, `b = (2 A³ - 9 A)/(27 B³)`.
2. **Exact x-only Montgomery doubling**:
   - `mont_two_nsmul_eq_zero_iff`: `2 • P = 0 ↔ P = 0 ∨ ptY P = 0`.
   - `mont_double_x_div_4y2` & `mont_double_x`:
     `x([2]P) = (x² - 1)² / (4 y²) = (x² - 1)² / (4 x (x² + A x + 1))`.
   - `montAB_double_x_B_indep`: `B * u([2]P) = (x² - 1)² / (4 x (x² + A x + 1))` (`B`-independence).
3. **Exact x-only Montgomery differential-addition biquadratic laws**:
   - `mont_diff_add_sum`: `x(P+Q) + x(P-Q) = 2 ((x₁ x₂ + 1)(x₁ + x₂) + 2 A x₁ x₂) / (x₁ - x₂)²`.
   - `mont_diff_add_prod`: `x(P+Q) * x(P-Q) = (x₁ x₂ - 1)² / (x₁ - x₂)²`.
   - `mont_diff_add_biquadratic`: `x(P+Q) * x(P-Q) * (x₁ - x₂)² = (x₁ x₂ - 1)²`.
4. **Affine & projective Montgomery ladder step soundness**:
   - `mont_ladder_step_zero` & `mont_ladder_step_one`: exact `(k•P, (k+1)•P) ↦ ((2k)•P, (2k+1)•P)`
     and `((2k+1)•P, (2k+2)•P)` x-coordinate transitions via `montXDbl` and `montXAdd`.
   - `montProjDbl_ratio` & `montProjAdd_ratio`: projective `(X : Z)` ladder step equivalence.
-/

open WeierstrassCurve
open WeierstrassCurve.Affine (Point)

namespace MontgomeryCurve

section Basics

variable {F : Type*} [Field F]

/-- Montgomery curve `M_A : y² = x³ + A x² + x` as a Mathlib `WeierstrassCurve.Affine`. -/
def montCurve (A : F) : WeierstrassCurve.Affine F where
  a₁ := 0
  a₂ := A
  a₃ := 0
  a₄ := 1
  a₆ := 0

/-- Scaled Montgomery curve `M_{A,B} : v² = u³ + (A/B) u² + (1/B²) u`, modeling
`B y² = x³ + A x² + x` via `(u, v) = (x/B, y/B)`. -/
def montCurveAB (A B : F) : WeierstrassCurve.Affine F where
  a₁ := 0
  a₂ := A / B
  a₃ := 0
  a₄ := 1 / B ^ 2
  a₆ := 0

/-- Short Weierstrass curve `Y² = X³ + a X + b`. -/
def shortCurve (a b : F) : WeierstrassCurve.Affine F where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

/-- Short Weierstrass `a`-parameter associated to `(A, B)`: `(3 - A²) / (3 B²)`. -/
def swA (A B : F) : F := (3 - A ^ 2) / (3 * B ^ 2)

/-- Short Weierstrass `b`-parameter associated to `(A, B)`: `(2 A³ - 9 A) / (27 B³)`. -/
def swB (A B : F) : F := (2 * A ^ 3 - 9 * A) / (27 * B ^ 3)

lemma ne4 (h2 : (2 : F) ≠ 0) : (4 : F) ≠ 0 := by
  have h : (4 : F) = 2 ^ 2 := by norm_num
  rw [h]
  exact pow_ne_zero 2 h2

lemma ne16 (h2 : (2 : F) ≠ 0) : (16 : F) ≠ 0 := by
  have h : (16 : F) = 2 ^ 4 := by norm_num
  rw [h]
  exact pow_ne_zero 4 h2

lemma ne27 (h3 : (3 : F) ≠ 0) : (27 : F) ≠ 0 := by
  have h : (27 : F) = 3 ^ 3 := by norm_num
  rw [h]
  exact pow_ne_zero 3 h3

lemma montCurve_eq_AB_one (A : F) : montCurve A = montCurveAB A 1 := by
  unfold montCurve montCurveAB
  congr 1 <;> simp

lemma montCurve_equation (A x y : F) :
    (montCurve A).Equation x y ↔ y ^ 2 = x ^ 3 + A * x ^ 2 + x := by
  rw [Affine.equation_iff]
  simp only [montCurve]
  constructor <;> intro h <;> linear_combination h

lemma montCurveAB_equation (A B u v : F) :
    (montCurveAB A B).Equation u v ↔ v ^ 2 = u ^ 3 + (A / B) * u ^ 2 + (1 / B ^ 2) * u := by
  rw [Affine.equation_iff]
  simp only [montCurveAB]
  constructor <;> intro h <;> linear_combination h

lemma montCurveAB_equation_scaled {A B x y : F} (hB : B ≠ 0) :
    (montCurveAB A B).Equation (x / B) (y / B) ↔ B * y ^ 2 = x ^ 3 + A * x ^ 2 + x := by
  rw [montCurveAB_equation]
  constructor
  · intro h
    have hmul : (y / B) ^ 2 * B ^ 3 =
        ((x / B) ^ 3 + A / B * (x / B) ^ 2 + 1 / B ^ 2 * (x / B)) * B ^ 3 :=
      congrArg (· * B ^ 3) h
    field_simp [hB] at hmul
    linear_combination hmul
  · intro h
    field_simp [hB]
    linear_combination h

lemma shortCurve_equation (a b X Y : F) :
    (shortCurve a b).Equation X Y ↔ Y ^ 2 = X ^ 3 + a * X + b := by
  rw [Affine.equation_iff]
  simp only [shortCurve]
  constructor <;> intro h <;> linear_combination h

lemma montCurve_negY (A x y : F) : (montCurve A).negY x y = -y := by
  simp [Affine.negY, montCurve]

lemma montCurveAB_negY (A B u v : F) : (montCurveAB A B).negY u v = -v := by
  simp [Affine.negY, montCurveAB]

lemma shortCurve_negY (a b X Y : F) : (shortCurve a b).negY X Y = -Y := by
  simp [Affine.negY, shortCurve]

/-- Exact discriminant of `montCurve A`: `Δ = 16 (A² - 4)`. -/
theorem montCurve_discriminant (A : F) :
    (montCurve A).Δ = 16 * (A ^ 2 - 4) := by
  simp only [montCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- Exact discriminant of `montCurveAB A B`: `Δ = 16 (A² - 4) / B⁶`. -/
theorem montCurveAB_discriminant {A B : F} (hB : B ≠ 0) :
    (montCurveAB A B).Δ = 16 * (A ^ 2 - 4) / B ^ 6 := by
  simp only [montCurveAB, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  field_simp [hB]
  ring

/-- The short Weierstrass model has the exact same discriminant `16 (A² - 4) / B⁶`. -/
theorem shortCurve_sw_discriminant {A B : F} (h3 : (3 : F) ≠ 0) (hB : B ≠ 0) :
    (shortCurve (swA A B) (swB A B)).Δ = 16 * (A ^ 2 - 4) / B ^ 6 := by
  have h27 : (27 : F) ≠ 0 := ne27 h3
  simp only [shortCurve, swA, swB, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  field_simp [h3, h27, hB]
  ring

/-- Nonsingularity of `montCurve A` when `(2 : F) ≠ 0` and `A² ≠ 4`. -/
theorem montCurve_discriminant_ne_zero {A : F} (h2 : (2 : F) ≠ 0) (hA : A ^ 2 ≠ 4) :
    (montCurve A).Δ ≠ 0 := by
  rw [montCurve_discriminant]
  exact mul_ne_zero (ne16 h2) (sub_ne_zero.mpr hA)

/-- Nonsingularity of `montCurveAB A B` when `(2 : F) ≠ 0`, `A² ≠ 4`, and `B ≠ 0`. -/
theorem montCurveAB_discriminant_ne_zero {A B : F} (h2 : (2 : F) ≠ 0) (hA : A ^ 2 ≠ 4)
    (hB : B ≠ 0) :
    (montCurveAB A B).Δ ≠ 0 := by
  rw [montCurveAB_discriminant hB]
  exact div_ne_zero (mul_ne_zero (ne16 h2) (sub_ne_zero.mpr hA)) (pow_ne_zero 6 hB)

/-- Nonsingularity of the associated short Weierstrass curve. -/
theorem shortCurve_sw_discriminant_ne_zero {A B : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hA : A ^ 2 ≠ 4) (hB : B ≠ 0) :
    (shortCurve (swA A B) (swB A B)).Δ ≠ 0 := by
  rw [shortCurve_sw_discriminant h3 hB]
  exact div_ne_zero (mul_ne_zero (ne16 h2) (sub_ne_zero.mpr hA)) (pow_ne_zero 6 hB)

/-- Polynomial shift identity linking `montCurveAB A B` and `shortCurve (swA A B) (swB A B)`. -/
lemma shift_cubic_identity {A B u : F} (h3 : (3 : F) ≠ 0) (hB : B ≠ 0) :
    (u + A / (3 * B)) ^ 3 + swA A B * (u + A / (3 * B)) + swB A B =
      u ^ 3 + (A / B) * u ^ 2 + (1 / B ^ 2) * u := by
  have h27 : (27 : F) ≠ 0 := ne27 h3
  unfold swA swB
  field_simp [h3, h27, hB]
  ring

/-- Polynomial derivative identity under the horizontal shift `X = u + A / (3 B)`. -/
lemma shift_deriv_identity {A B u : F} (h3 : (3 : F) ≠ 0) (hB : B ≠ 0) :
    3 * (u + A / (3 * B)) ^ 2 + swA A B = 3 * u ^ 2 + 2 * (A / B) * u + 1 / B ^ 2 := by
  unfold swA
  field_simp [h3, hB]
  ring

lemma montAB_equation_iff_short {A B u v : F} (h3 : (3 : F) ≠ 0) (hB : B ≠ 0) :
    (montCurveAB A B).Equation u v ↔
      (shortCurve (swA A B) (swB A B)).Equation (u + A / (3 * B)) v := by
  rw [montCurveAB_equation, shortCurve_equation, shift_cubic_identity h3 hB]

lemma montAB_nonsingular_iff_short {A B u v : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hA : A ^ 2 ≠ 4) (hB : B ≠ 0) :
    (montCurveAB A B).Nonsingular u v ↔
      (shortCurve (swA A B) (swB A B)).Nonsingular (u + A / (3 * B)) v := by
  have hΔM := montCurveAB_discriminant_ne_zero h2 hA hB
  have hΔS := shortCurve_sw_discriminant_ne_zero h2 h3 hA hB
  rw [← (montCurveAB A B).equation_iff_nonsingular_of_Δ_ne_zero hΔM,
      ← (shortCurve (swA A B) (swB A B)).equation_iff_nonsingular_of_Δ_ne_zero hΔS]
  exact montAB_equation_iff_short h3 hB

end Basics

section Isomorphism

variable {F : Type*} [Field F] [DecidableEq F]

omit [DecidableEq F] in
lemma point_some_ext {W : WeierstrassCurve.Affine F} {x1 y1 x2 y2 : F}
    {h1 : W.Nonsingular x1 y1} {h2 : W.Nonsingular x2 y2}
    (hx : x1 = x2) (hy : y1 = y2) :
    (Point.some x1 y1 h1 : W.Point) = Point.some x2 y2 h2 :=
  (Point.some.injEq _ _ _ _ _ _).mpr ⟨hx, hy⟩

lemma montAB_slope_eq_short {A B u1 u2 v1 v2 : F} (h3 : (3 : F) ≠ 0) (hB : B ≠ 0) :
    (shortCurve (swA A B) (swB A B)).slope (u1 + A / (3 * B)) (u2 + A / (3 * B)) v1 v2 =
      (montCurveAB A B).slope u1 u2 v1 v2 := by
  by_cases hx : u1 = u2
  · subst hx
    by_cases hy : v1 = (montCurveAB A B).negY u1 v2
    · have hy' : v1 = (shortCurve (swA A B) (swB A B)).negY (u1 + A / (3 * B)) v2 := by
        rw [shortCurve_negY]
        rwa [montCurveAB_negY] at hy
      rw [Affine.slope_of_Y_eq rfl hy', Affine.slope_of_Y_eq rfl hy]
    · have hy' : v1 ≠ (shortCurve (swA A B) (swB A B)).negY (u1 + A / (3 * B)) v2 := by
        rw [shortCurve_negY]
        rwa [montCurveAB_negY] at hy
      rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy,
          shortCurve_negY, montCurveAB_negY]
      simp only [shortCurve, montCurveAB]
      have hd := shift_deriv_identity (A := A) (B := B) (u := u1) h3 hB
      have hnum : 3 * (u1 + A / (3 * B)) ^ 2 + 2 * 0 * (u1 + A / (3 * B)) + swA A B - 0 * v1 =
          3 * u1 ^ 2 + 2 * (A / B) * u1 + 1 / B ^ 2 - 0 * v1 := by
        linear_combination hd
      rw [hnum]
  · have hx' : u1 + A / (3 * B) ≠ u2 + A / (3 * B) := fun h => hx (add_right_cancel h)
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hsub : (u1 + A / (3 * B)) - (u2 + A / (3 * B)) = u1 - u2 := by ring
    rw [hsub]

omit [DecidableEq F] in
lemma montAB_addX_eq_short {A B u1 u2 L : F} (h3 : (3 : F) ≠ 0) (hB : B ≠ 0) :
    (shortCurve (swA A B) (swB A B)).addX (u1 + A / (3 * B)) (u2 + A / (3 * B)) L =
      (montCurveAB A B).addX u1 u2 L + A / (3 * B) := by
  simp only [Affine.addX, shortCurve, montCurveAB]
  field_simp [h3, hB]
  ring

omit [DecidableEq F] in
lemma montAB_addY_eq_short {A B u1 u2 v1 L : F} (h3 : (3 : F) ≠ 0) (hB : B ≠ 0) :
    (shortCurve (swA A B) (swB A B)).addY (u1 + A / (3 * B)) (u2 + A / (3 * B)) v1 L =
      (montCurveAB A B).addY u1 u2 v1 L := by
  simp only [Affine.addY, Affine.negAddY, shortCurve_negY, montCurveAB_negY]
  rw [montAB_addX_eq_short h3 hB]
  ring

/-- Forward map `(u, v) ↦ (u + A/(3 B), v)` from `montCurveAB A B` to `shortCurve (swA A B) (swB A B)`. -/
def montABToShortFun {A B : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hA : A ^ 2 ≠ 4) (hB : B ≠ 0) :
    (montCurveAB A B).Point → (shortCurve (swA A B) (swB A B)).Point
  | Point.zero => Point.zero
  | Point.some u v h =>
      Point.some (u + A / (3 * B)) v ((montAB_nonsingular_iff_short h2 h3 hA hB).mp h)

/-- Inverse map `(X, Y) ↦ (X - A/(3 B), Y)` from `shortCurve (swA A B) (swB A B)` to `montCurveAB A B`. -/
def shortToMontABFun {A B : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hA : A ^ 2 ≠ 4) (hB : B ≠ 0) :
    (shortCurve (swA A B) (swB A B)).Point → (montCurveAB A B).Point
  | Point.zero => Point.zero
  | Point.some X Y h =>
      Point.some (X - A / (3 * B)) Y ((montAB_nonsingular_iff_short h2 h3 hA hB).mpr (by
        have hX : X - A / (3 * B) + A / (3 * B) = X := sub_add_cancel X _
        rwa [hX]))

/-- Part (1): Explicit `AddEquiv` group isomorphism between `montCurveAB A B` (`B y² = x³ + A x² + x`
under `(u, v) = (x/B, y/B)`) and `shortCurve (swA A B) (swB A B)` directly on Mathlib
`WeierstrassCurve.Affine.Point`. -/
def montABToShortEquiv {A B : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hA : A ^ 2 ≠ 4) (hB : B ≠ 0) :
    (montCurveAB A B).Point ≃+ (shortCurve (swA A B) (swB A B)).Point where
  toFun := montABToShortFun h2 h3 hA hB
  invFun := shortToMontABFun h2 h3 hA hB
  left_inv P := by
    cases P with
    | zero => rfl
    | some u v h =>
        simp only [montABToShortFun, shortToMontABFun]
        exact point_some_ext (add_sub_cancel_right _ _) rfl
  right_inv P := by
    cases P with
    | zero => rfl
    | some X Y h =>
        simp only [montABToShortFun, shortToMontABFun]
        exact point_some_ext (sub_add_cancel _ _) rfl
  map_add' P Q := by
    cases P with
    | zero =>
      change montABToShortFun h2 h3 hA hB (0 + Q) = 0 + montABToShortFun h2 h3 hA hB Q
      rw [zero_add, zero_add]
    | some u1 v1 hP =>
      cases Q with
      | zero =>
        change montABToShortFun h2 h3 hA hB (Point.some u1 v1 hP + 0) =
          montABToShortFun h2 h3 hA hB (Point.some u1 v1 hP) + 0
        rw [add_zero, add_zero]
      | some u2 v2 hQ =>
        by_cases hx : u1 = u2
        · by_cases hy : v1 = (montCurveAB A B).negY u2 v2
          · have hx' : u1 + A / (3 * B) = u2 + A / (3 * B) := congrArg (· + A / (3 * B)) hx
            have hy' : v1 = (shortCurve (swA A B) (swB A B)).negY (u2 + A / (3 * B)) v2 := by
              rw [shortCurve_negY]
              rwa [montCurveAB_negY] at hy
            rw [Point.add_of_Y_eq hx hy, Point.zero_def]
            simp only [montABToShortFun]
            rw [Point.add_of_Y_eq hx' hy', Point.zero_def]
          · have hy' : v1 ≠ (shortCurve (swA A B) (swB A B)).negY (u2 + A / (3 * B)) v2 := by
              rw [shortCurve_negY]
              rwa [montCurveAB_negY] at hy
            rw [Point.add_of_Y_ne hy]
            simp only [montABToShortFun]
            rw [Point.add_of_Y_ne hy']
            apply point_some_ext
            · rw [montAB_slope_eq_short h3 hB, montAB_addX_eq_short h3 hB]
            · rw [montAB_slope_eq_short h3 hB, montAB_addY_eq_short h3 hB]
        · have hx' : u1 + A / (3 * B) ≠ u2 + A / (3 * B) := fun h => hx (add_right_cancel h)
          rw [Point.add_of_X_ne hx]
          simp only [montABToShortFun]
          rw [Point.add_of_X_ne hx']
          apply point_some_ext
          · rw [montAB_slope_eq_short h3 hB, montAB_addX_eq_short h3 hB]
          · rw [montAB_slope_eq_short h3 hB, montAB_addY_eq_short h3 hB]

/-- Explicit `AddEquiv` group isomorphism between `montCurve A` (`y² = x³ + A x² + x`) and
`shortCurve ((3 - A²)/3) ((2 A³ - 9 A)/27)` via `(x, y) ↦ (x + A/3, y)`. -/
def montToShortEquiv {A : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hA : A ^ 2 ≠ 4) :
    (montCurve A).Point ≃+ (shortCurve (swA A 1) (swB A 1)).Point := by
  rw [montCurve_eq_AB_one A]
  exact montABToShortEquiv h2 h3 hA one_ne_zero

theorem montABToShortEquiv_apply_some {A B u v : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hA : A ^ 2 ≠ 4) (hB : B ≠ 0) (h : (montCurveAB A B).Nonsingular u v) :
    montABToShortEquiv h2 h3 hA hB (Point.some u v h) =
      Point.some (u + A / (3 * B)) v ((montAB_nonsingular_iff_short h2 h3 hA hB).mp h) :=
  rfl

end Isomorphism

section DoublingAndDiffAdd

variable {F : Type*} [Field F] [DecidableEq F]

/-- Total x-coordinate extractor on `W.Point` (returning `0` at `Point.zero`). -/
def ptX {W : WeierstrassCurve.Affine F} : W.Point → F
  | Point.zero => 0
  | Point.some x _ _ => x

/-- Total y-coordinate extractor on `W.Point` (returning `0` at `Point.zero`). -/
def ptY {W : WeierstrassCurve.Affine F} : W.Point → F
  | Point.zero => 0
  | Point.some _ y _ => y

omit [DecidableEq F] in
@[simp] lemma ptX_some {W : WeierstrassCurve.Affine F} {x y : F} (h : W.Nonsingular x y) :
    ptX (Point.some x y h : W.Point) = x := rfl

omit [DecidableEq F] in
@[simp] lemma ptY_some {W : WeierstrassCurve.Affine F} {x y : F} (h : W.Nonsingular x y) :
    ptY (Point.some x y h : W.Point) = y := rfl

/-- Explicit x-only Montgomery doubling formula `(x² - 1)² / (4 x (x² + A x + 1))`. -/
def montXDbl (A x : F) : F := (x ^ 2 - 1) ^ 2 / (4 * x * (x ^ 2 + A * x + 1))

/-- Explicit x-only Montgomery differential-addition formula `(x₁ x₂ - 1)² / (x_d (x₁ - x₂)²)`. -/
def montXAdd (x1 x2 xd : F) : F := (x1 * x2 - 1) ^ 2 / (xd * (x1 - x2) ^ 2)

/-- 2-torsion characterization on `montCurve A`: `2 • P = 0 ↔ P = 0 ∨ ptY P = 0`. -/
theorem mont_two_nsmul_eq_zero_iff {A : F} (h2 : (2 : F) ≠ 0) (P : (montCurve A).Point) :
    2 • P = 0 ↔ P = 0 ∨ ptY P = 0 := by
  rw [two_nsmul]
  cases P with
  | zero =>
    exact iff_of_true (by change (0 : (montCurve A).Point) + 0 = 0; simp) (Or.inl rfl)
  | some x y h =>
    simp only [ptY_some]
    have hne0 : (Point.some x y h : (montCurve A).Point) ≠ 0 := by
      intro hc
      cases hc
    simp only [hne0, false_or]
    by_cases hy : y = 0
    · have hyn : y = (montCurve A).negY x y := by rw [montCurve_negY, hy, neg_zero]
      rw [Point.add_of_Y_eq rfl hyn]
      exact iff_of_true rfl hy
    · have hyn : y ≠ (montCurve A).negY x y := by
        rw [montCurve_negY]
        intro heq
        have h2y : 2 * y = 0 := by linear_combination heq
        exact hy ((mul_eq_zero.mp h2y).resolve_left h2)
      rw [Point.add_of_Y_ne hyn]
      constructor
      · intro hc; cases hc
      · intro hc; exact absurd hc hy

omit [DecidableEq F] in
/-- On `montCurve A`, `y ≠ 0` implies `x ≠ 0` and `x² + A x + 1 ≠ 0`. -/
lemma mont_y_ne_zero_implies {A x y : F} (heq : (montCurve A).Equation x y) (hy : y ≠ 0) :
    x ≠ 0 ∧ x ^ 2 + A * x + 1 ≠ 0 := by
  rw [montCurve_equation] at heq
  have hfac : x * (x ^ 2 + A * x + 1) = y ^ 2 := by linear_combination -heq
  have hprod : x * (x ^ 2 + A * x + 1) ≠ 0 := by rw [hfac]; exact pow_ne_zero 2 hy
  exact mul_ne_zero_iff.mp hprod

/-- Tangent slope on `montCurve A` at an affine point `(x, y)` with `y ≠ 0`. -/
lemma mont_slope_self {A x y : F} (h2 : (2 : F) ≠ 0) (hy : y ≠ 0) :
    (montCurve A).slope x x y y = (3 * x ^ 2 + 2 * A * x + 1) / (2 * y) := by
  have hyn : y ≠ (montCurve A).negY x y := by
    rw [montCurve_negY]
    intro heq
    exact hy ((mul_eq_zero.mp (by linear_combination heq : 2 * y = 0)).resolve_left h2)
  rw [Affine.slope_of_Y_ne rfl hyn, montCurve_negY]
  simp only [montCurve]
  ring

/-- Secant slope on `montCurve A` for distinct x-coordinates `x1 ≠ x2`. -/
lemma mont_slope_ne {A x1 x2 y1 y2 : F} (hx : x1 ≠ x2) :
    (montCurve A).slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) :=
  Affine.slope_of_X_ne hx

/-- Part (2a): Exact x-only Montgomery doubling formula in terms of `4 y²`:
`ptX (2 • P) = (x² - 1)² / (4 y²)` directly on Mathlib `(montCurve A).Point`. -/
theorem mont_double_x_div_4y2 {A x y : F} (h2 : (2 : F) ≠ 0)
    (h : (montCurve A).Nonsingular x y) (hy : y ≠ 0) :
    ptX (2 • (Point.some x y h : (montCurve A).Point)) = (x ^ 2 - 1) ^ 2 / (4 * y ^ 2) := by
  have h4 : (4 : F) ≠ 0 := ne4 h2
  have hyn : y ≠ (montCurve A).negY x y := by
    rw [montCurve_negY]
    intro heq
    exact hy ((mul_eq_zero.mp (by linear_combination heq : 2 * y = 0)).resolve_left h2)
  have heq : y ^ 2 = x ^ 3 + A * x ^ 2 + x := (montCurve_equation A x y).mp h.1
  rw [two_nsmul, Point.add_of_Y_ne hyn, ptX_some]
  rw [Affine.addX, mont_slope_self h2 hy]
  simp only [montCurve]
  field_simp [h2, h4, hy]
  rw [heq]
  ring

/-- Part (2b): Exact x-only Montgomery doubling formula directly on Mathlib `(montCurve A).Point`:
`ptX (2 • P) = (x² - 1)² / (4 x (x² + A x + 1)) = montXDbl A x`. -/
theorem mont_double_x {A x y : F} (h2 : (2 : F) ≠ 0)
    (h : (montCurve A).Nonsingular x y) (hy : y ≠ 0) :
    ptX (2 • (Point.some x y h : (montCurve A).Point)) = montXDbl A x := by
  rw [mont_double_x_div_4y2 h2 h hy]
  unfold montXDbl
  have heq : y ^ 2 = x ^ 3 + A * x ^ 2 + x := (montCurve_equation A x y).mp h.1
  have hden : 4 * y ^ 2 = 4 * x * (x ^ 2 + A * x + 1) := by linear_combination 4 * heq
  rw [hden]

/-- `B`-independence of x-only doubling on `montCurveAB A B`: for `(u, v) = (x/B, y/B)` on
`montCurveAB A B` with `v ≠ 0`, `B * ptX (2 • P) = montXDbl A x`. -/
theorem montAB_double_x_B_indep {A B x y : F} (h2 : (2 : F) ≠ 0) (hB : B ≠ 0)
    (h : (montCurveAB A B).Nonsingular (x / B) (y / B)) (hy : y ≠ 0) :
    B * ptX (2 • (Point.some (x / B) (y / B) h : (montCurveAB A B).Point)) = montXDbl A x := by
  have h4 : (4 : F) ≠ 0 := ne4 h2
  have hv : y / B ≠ 0 := div_ne_zero hy hB
  have hvn : y / B ≠ (montCurveAB A B).negY (x / B) (y / B) := by
    rw [montCurveAB_negY]
    intro heq
    exact hv ((mul_eq_zero.mp (by linear_combination heq : 2 * (y / B) = 0)).resolve_left h2)
  have hBy2 : B * y ^ 2 = x ^ 3 + A * x ^ 2 + x := (montCurveAB_equation_scaled hB).mp h.1
  have hxne : x ≠ 0 ∧ x ^ 2 + A * x + 1 ≠ 0 := by
    have hfac : x * (x ^ 2 + A * x + 1) = B * y ^ 2 := by linear_combination -hBy2
    have hprod : x * (x ^ 2 + A * x + 1) ≠ 0 := by
      rw [hfac]; exact mul_ne_zero hB (pow_ne_zero 2 hy)
    exact mul_ne_zero_iff.mp hprod
  have hL : (montCurveAB A B).slope (x / B) (x / B) (y / B) (y / B) =
      (3 * x ^ 2 + 2 * A * x + 1) / (2 * B * y) := by
    rw [Affine.slope_of_Y_ne rfl hvn, montCurveAB_negY]
    simp only [montCurveAB]
    have hden : y / B - -(y / B) = 2 * (y / B) := by ring
    rw [hden]
    field_simp [h2, hB, hy]
    ring
  rw [two_nsmul, Point.add_of_Y_ne hvn, ptX_some]
  rw [Affine.addX, hL]
  simp only [montCurveAB, montXDbl]
  have h1 : B * (((3 * x ^ 2 + 2 * A * x + 1) / (2 * B * y)) ^ 2 +
      0 * ((3 * x ^ 2 + 2 * A * x + 1) / (2 * B * y)) - A / B - x / B - x / B) =
      ((3 * x ^ 2 + 2 * A * x + 1) ^ 2 - 4 * (A + 2 * x) * (B * y ^ 2)) / (4 * (B * y ^ 2)) := by
    field_simp [h2, h4, hB, hy]
    ring
  rw [h1, hBy2]
  field_simp [h2, h4, hxne.1, hxne.2]
  ring

/-- Explicit x-coordinate of `P + Q` on `montCurve A` when `x1 ≠ x2`. -/
lemma mont_add_x_ne {A x1 y1 x2 y2 : F}
    (hP : (montCurve A).Nonsingular x1 y1) (hQ : (montCurve A).Nonsingular x2 y2)
    (hx : x1 ≠ x2) :
    ptX ((Point.some x1 y1 hP : (montCurve A).Point) + Point.some x2 y2 hQ) =
      ((y1 - y2) / (x1 - x2)) ^ 2 - A - x1 - x2 := by
  rw [Point.add_of_X_ne hx, ptX_some]
  rw [Affine.addX, mont_slope_ne hx]
  simp only [montCurve]
  ring

/-- Explicit x-coordinate of `P - Q` on `montCurve A` when `x1 ≠ x2`. -/
lemma mont_sub_x_ne {A x1 y1 x2 y2 : F}
    (hP : (montCurve A).Nonsingular x1 y1) (hQ : (montCurve A).Nonsingular x2 y2)
    (hx : x1 ≠ x2) :
    ptX ((Point.some x1 y1 hP : (montCurve A).Point) - Point.some x2 y2 hQ) =
      ((y1 + y2) / (x1 - x2)) ^ 2 - A - x1 - x2 := by
  rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne hx, ptX_some]
  rw [Affine.addX, montCurve_negY, mont_slope_ne hx]
  simp only [montCurve]
  ring

/-- Part (3a): Exact Montgomery differential-addition sum identity on Mathlib `(montCurve A).Point`:
`x(P + Q) + x(P - Q) = 2 * ((x₁ x₂ + 1)(x₁ + x₂) + 2 A x₁ x₂) / (x₁ - x₂)²`. -/
theorem mont_diff_add_sum {A x1 y1 x2 y2 : F}
    (hP : (montCurve A).Nonsingular x1 y1) (hQ : (montCurve A).Nonsingular x2 y2)
    (hx : x1 ≠ x2) :
    ptX ((Point.some x1 y1 hP : (montCurve A).Point) + Point.some x2 y2 hQ) +
      ptX ((Point.some x1 y1 hP : (montCurve A).Point) - Point.some x2 y2 hQ) =
      2 * ((x1 * x2 + 1) * (x1 + x2) + 2 * A * x1 * x2) / (x1 - x2) ^ 2 := by
  have he1 : y1 ^ 2 = x1 ^ 3 + A * x1 ^ 2 + x1 := (montCurve_equation A x1 y1).mp hP.1
  have he2 : y2 ^ 2 = x2 ^ 3 + A * x2 ^ 2 + x2 := (montCurve_equation A x2 y2).mp hQ.1
  have hxd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  rw [mont_add_x_ne hP hQ hx, mont_sub_x_ne hP hQ hx]
  field_simp [hxd]
  linear_combination 2 * he1 + 2 * he2

/-- Part (3b): Exact Montgomery differential-addition product identity on Mathlib `(montCurve A).Point`:
`x(P + Q) * x(P - Q) = (x₁ x₂ - 1)² / (x₁ - x₂)²`. -/
theorem mont_diff_add_prod {A x1 y1 x2 y2 : F}
    (hP : (montCurve A).Nonsingular x1 y1) (hQ : (montCurve A).Nonsingular x2 y2)
    (hx : x1 ≠ x2) :
    ptX ((Point.some x1 y1 hP : (montCurve A).Point) + Point.some x2 y2 hQ) *
      ptX ((Point.some x1 y1 hP : (montCurve A).Point) - Point.some x2 y2 hQ) =
      (x1 * x2 - 1) ^ 2 / (x1 - x2) ^ 2 := by
  have he1 : y1 ^ 2 = x1 ^ 3 + A * x1 ^ 2 + x1 := (montCurve_equation A x1 y1).mp hP.1
  have he2 : y2 ^ 2 = x2 ^ 3 + A * x2 ^ 2 + x2 := (montCurve_equation A x2 y2).mp hQ.1
  have hxd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  rw [mont_add_x_ne hP hQ hx, mont_sub_x_ne hP hQ hx]
  field_simp [hxd]
  linear_combination
    (y1 ^ 2 + x1 ^ 3 + A * x1 ^ 2 + x1 - 2 * y2 ^ 2 - 2 * (A + x1 + x2) * (x1 - x2) ^ 2) * he1 +
    (y2 ^ 2 + x2 ^ 3 + A * x2 ^ 2 + x2 - 2 * (x1 ^ 3 + A * x1 ^ 2 + x1) -
      2 * (A + x1 + x2) * (x1 - x2) ^ 2) * he2

/-- Part (4a): Cleared-denominator affine Montgomery differential-addition biquadratic relation:
`x(P + Q) * x(P - Q) * (x₁ - x₂)² = (x₁ x₂ - 1)²`. -/
theorem mont_diff_add_biquadratic {A x1 y1 x2 y2 : F}
    (hP : (montCurve A).Nonsingular x1 y1) (hQ : (montCurve A).Nonsingular x2 y2)
    (hx : x1 ≠ x2) :
    ptX ((Point.some x1 y1 hP : (montCurve A).Point) + Point.some x2 y2 hQ) *
      ptX ((Point.some x1 y1 hP : (montCurve A).Point) - Point.some x2 y2 hQ) * (x1 - x2) ^ 2 =
      (x1 * x2 - 1) ^ 2 := by
  have hxd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  rw [mont_diff_add_prod hP hQ hx]
  exact div_mul_cancel₀ _ (pow_ne_zero 2 hxd)

/-- Explicit x-only differential addition: whenever `x(P - Q) ≠ 0`,
`x(P + Q) = montXAdd x1 x2 (x(P - Q))`. -/
theorem mont_diff_add_x {A x1 y1 x2 y2 : F}
    (hP : (montCurve A).Nonsingular x1 y1) (hQ : (montCurve A).Nonsingular x2 y2)
    (hx : x1 ≠ x2)
    (hxdiff : ptX ((Point.some x1 y1 hP : (montCurve A).Point) - Point.some x2 y2 hQ) ≠ 0) :
    ptX ((Point.some x1 y1 hP : (montCurve A).Point) + Point.some x2 y2 hQ) =
      montXAdd x1 x2 (ptX ((Point.some x1 y1 hP : (montCurve A).Point) - Point.some x2 y2 hQ)) := by
  unfold montXAdd
  have hxd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have hbiq := mont_diff_add_biquadratic hP hQ hx
  field_simp [hxdiff, hxd]
  linear_combination hbiq

/-- Part (4b): Montgomery ladder bit-0 step correctness:
given `(R₀, R₁) = (k • P, (k + 1) • P)` with `R₀ = (x₀, y₀)`, `R₁ = (x₁, y₁)`, `P = (x_P, y_P)`,
the bit-0 transition `((2k) • P, (2k + 1) • P) = (2 • R₀, R₀ + R₁)` has exact x-coordinates
`(montXDbl A x₀, montXAdd x₀ x₁ x_P)`. -/
theorem mont_ladder_step_zero {A xP yP x0 y0 x1 y1 : F} (h2 : (2 : F) ≠ 0)
    (hP : (montCurve A).Nonsingular xP yP)
    (h0 : (montCurve A).Nonsingular x0 y0)
    (h1 : (montCurve A).Nonsingular x1 y1)
    (k : ℕ)
    (hk0 : k • (Point.some xP yP hP : (montCurve A).Point) = Point.some x0 y0 h0)
    (hk1 : (k + 1) • (Point.some xP yP hP : (montCurve A).Point) = Point.some x1 y1 h1)
    (hy0 : y0 ≠ 0) (hx01 : x0 ≠ x1) (hxP : xP ≠ 0) :
    ptX ((2 * k) • (Point.some xP yP hP : (montCurve A).Point)) = montXDbl A x0 ∧
      ptX ((2 * k + 1) • (Point.some xP yP hP : (montCurve A).Point)) = montXAdd x0 x1 xP := by
  have hdiff : (Point.some x1 y1 h1 : (montCurve A).Point) - Point.some x0 y0 h0 =
      Point.some xP yP hP := by
    rw [← hk1, ← hk0, add_nsmul, one_nsmul, add_sub_cancel_left]
  have hdiff_neg : (Point.some x0 y0 h0 : (montCurve A).Point) - Point.some x1 y1 h1 =
      -Point.some xP yP hP := by
    rw [← neg_sub, hdiff]
  have hptX_diff : ptX ((Point.some x0 y0 h0 : (montCurve A).Point) - Point.some x1 y1 h1) = xP := by
    rw [hdiff_neg, Point.neg_some, ptX_some]
  constructor
  · rw [mul_comm 2 k, mul_nsmul, hk0]
    exact mont_double_x h2 h0 hy0
  · have hsum : (2 * k + 1) • (Point.some xP yP hP : (montCurve A).Point) =
        Point.some x0 y0 h0 + Point.some x1 y1 h1 := by
      rw [← hk0, ← hk1, ← add_nsmul]
      congr 1
      omega
    rw [hsum]
    have hadd := mont_diff_add_x h0 h1 hx01 (by rw [hptX_diff]; exact hxP)
    rwa [hptX_diff] at hadd

/-- Part (4c): Montgomery ladder bit-1 step correctness:
given `(R₀, R₁) = (k • P, (k + 1) • P)` with `R₀ = (x₀, y₀)`, `R₁ = (x₁, y₁)`, `P = (x_P, y_P)`,
the bit-1 transition `((2k + 1) • P, (2k + 2) • P) = (R₀ + R₁, 2 • R₁)` has exact x-coordinates
`(montXAdd x₀ x₁ x_P, montXDbl A x₁)`. -/
theorem mont_ladder_step_one {A xP yP x0 y0 x1 y1 : F} (h2 : (2 : F) ≠ 0)
    (hP : (montCurve A).Nonsingular xP yP)
    (h0 : (montCurve A).Nonsingular x0 y0)
    (h1 : (montCurve A).Nonsingular x1 y1)
    (k : ℕ)
    (hk0 : k • (Point.some xP yP hP : (montCurve A).Point) = Point.some x0 y0 h0)
    (hk1 : (k + 1) • (Point.some xP yP hP : (montCurve A).Point) = Point.some x1 y1 h1)
    (hy1 : y1 ≠ 0) (hx01 : x0 ≠ x1) (hxP : xP ≠ 0) :
    ptX ((2 * k + 1) • (Point.some xP yP hP : (montCurve A).Point)) = montXAdd x0 x1 xP ∧
      ptX ((2 * k + 2) • (Point.some xP yP hP : (montCurve A).Point)) = montXDbl A x1 := by
  have hdiff : (Point.some x1 y1 h1 : (montCurve A).Point) - Point.some x0 y0 h0 =
      Point.some xP yP hP := by
    rw [← hk1, ← hk0, add_nsmul, one_nsmul, add_sub_cancel_left]
  have hdiff_neg : (Point.some x0 y0 h0 : (montCurve A).Point) - Point.some x1 y1 h1 =
      -Point.some xP yP hP := by
    rw [← neg_sub, hdiff]
  have hptX_diff : ptX ((Point.some x0 y0 h0 : (montCurve A).Point) - Point.some x1 y1 h1) = xP := by
    rw [hdiff_neg, Point.neg_some, ptX_some]
  constructor
  · have hsum : (2 * k + 1) • (Point.some xP yP hP : (montCurve A).Point) =
        Point.some x0 y0 h0 + Point.some x1 y1 h1 := by
      rw [← hk0, ← hk1, ← add_nsmul]
      congr 1
      omega
    rw [hsum]
    have hadd := mont_diff_add_x h0 h1 hx01 (by rw [hptX_diff]; exact hxP)
    rwa [hptX_diff] at hadd
  · have h2k2 : (2 * k + 2) • (Point.some xP yP hP : (montCurve A).Point) =
        2 • (Point.some x1 y1 h1 : (montCurve A).Point) := by
      rw [← hk1, ← mul_nsmul]
      congr 1
      omega
    rw [h2k2]
    exact mont_double_x h2 h1 hy1

/-- Projective `(X : Z)` Montgomery doubling numerator & denominator. -/
def montProjDbl (A X Z : F) : F × F :=
  ((X ^ 2 - Z ^ 2) ^ 2, 4 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2))

/-- Projective `(X : Z)` Montgomery differential-addition numerator & denominator. -/
def montProjAdd (X1 Z1 X2 Z2 Xd Zd : F) : F × F :=
  (Zd * (X1 * X2 - Z1 * Z2) ^ 2, Xd * (X1 * Z2 - Z1 * X2) ^ 2)

omit [DecidableEq F] in
/-- Projective doubling ratio equals affine `montXDbl A (X / Z)`. -/
theorem montProjDbl_ratio {A X Z : F} (h2 : (2 : F) ≠ 0) (hX : X ≠ 0) (hZ : Z ≠ 0)
    (hquad : X ^ 2 + A * X * Z + Z ^ 2 ≠ 0) :
    (montProjDbl A X Z).1 / (montProjDbl A X Z).2 = montXDbl A (X / Z) := by
  have h4 : (4 : F) ≠ 0 := ne4 h2
  unfold montProjDbl montXDbl
  have hq : (X / Z) ^ 2 + A * (X / Z) + 1 ≠ 0 := by
    have h : (X / Z) ^ 2 + A * (X / Z) + 1 = (X ^ 2 + A * X * Z + Z ^ 2) / Z ^ 2 := by
      field_simp [hZ]
    rw [h]
    exact div_ne_zero hquad (pow_ne_zero 2 hZ)
  field_simp [h4, hX, hZ, hquad, hq]

omit [DecidableEq F] in
/-- Projective differential-addition ratio equals affine `montXAdd (X1 / Z1) (X2 / Z2) (Xd / Zd)`. -/
theorem montProjAdd_ratio {X1 Z1 X2 Z2 Xd Zd : F}
    (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0) (hXd : Xd ≠ 0) (hZd : Zd ≠ 0)
    (hneq : X1 * Z2 ≠ Z1 * X2) :
    (montProjAdd X1 Z1 X2 Z2 Xd Zd).1 / (montProjAdd X1 Z1 X2 Z2 Xd Zd).2 =
      montXAdd (X1 / Z1) (X2 / Z2) (Xd / Zd) := by
  unfold montProjAdd montXAdd
  have hsub : X1 * Z2 - Z1 * X2 ≠ 0 := sub_ne_zero.mpr hneq
  have hsub' : X1 / Z1 - X2 / Z2 ≠ 0 := by
    have h : X1 / Z1 - X2 / Z2 = (X1 * Z2 - Z1 * X2) / (Z1 * Z2) := by field_simp [hZ1, hZ2]
    rw [h]
    exact div_ne_zero hsub (mul_ne_zero hZ1 hZ2)
  field_simp [hZ1, hZ2, hXd, hZd, hsub, hsub']

end DoublingAndDiffAdd

end MontgomeryCurve
