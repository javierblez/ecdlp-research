import Mathlib

/-!
# T-7721: Short Weierstrass Two-Torsion Criterion and Explicit Doubling Formulas

Standalone Lean 4 + Mathlib formalization for a generic short Weierstrass curve
`W : y² = x³ + a x + b` over a field `F` with `(2 : F) ≠ 0`, proving:
1. `(shortAffine a b).negY x y = -y` and point negation on `W.Point`.
2. Exact two-torsion criterion for any nonsingular point `P : (shortAffine a b).Point`:
   - `2 • P = 0 ↔ P = 0 ∨ ∃ x h, P = .some x 0 h`
   - `2 • P = 0 ↔ P = 0 ∨ pointY P = 0`
   - For affine points: `2 • .some x y h = 0 ↔ y = 0` (and implies `x³ + a x + b = 0`).
3. Tangent slope for `y ≠ 0`:
   `(shortAffine a b).slope x x y y = (3 * x² + a) / (2 * y)`.
4. Doubling x- and y-coordinates for `y ≠ 0`:
   - `(shortAffine a b).addX x x ((shortAffine a b).slope x x y y) = ((3 * x² + a) / (2 * y))² - 2 * x`
   - `(shortAffine a b).addY x x y ((shortAffine a b).slope x x y y) =
       ((3 * x² + a) / (2 * y)) * (x - (((3 * x² + a) / (2 * y))² - 2 * x)) - y`
   - Full `2 • .some x y h` identification in `(shortAffine a b).Point`.
   - Explicit rational doubling formula:
     `((3 * x² + a) / (2 * y))² - 2 * x = (x⁴ - 2 a x² - 8 b x + a²) / (4 (x³ + a x + b))`.
-/

namespace ECDLP.T7721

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

/-- Tangent doubling slope `λ = (3 x² + a) / (2 y)`. -/
def doubleSlope {F : Type*} [Field F] (a x y : F) : F :=
  (3 * x ^ 2 + a) / (2 * y)

/-- Explicit doubling x-coordinate `λ² - 2 x`. -/
def doubleX {F : Type*} [Field F] (a x y : F) : F :=
  (doubleSlope a x y) ^ 2 - 2 * x

/-- Explicit doubling y-coordinate `λ (x - x₂) - y`. -/
def doubleY {F : Type*} [Field F] (a x y : F) : F :=
  doubleSlope a x y * (x - doubleX a x y) - y

/-- Extract the y-coordinate of an affine point (`0` at the point at infinity). -/
def pointY {F : Type*} [Field F] {a b : F} : (shortAffine a b).Point → F
  | .zero => 0
  | .some _ y _ => y

section BasicInvariants

variable {R : Type*} [CommRing R]

theorem shortAffine_equation_iff (a b x y : R) :
    (shortAffine a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  simp [shortAffine, shortCurve, WeierstrassCurve.Affine.equation_iff]

/-- (1) `Affine.negY` on a short Weierstrass curve is `-y`. -/
theorem shortAffine_negY (a b x y : R) :
    (shortAffine a b).negY x y = -y := by
  simp [shortAffine, shortCurve, WeierstrassCurve.Affine.negY]

theorem shortAffine_addX_self (a b x m : R) :
    (shortAffine a b).addX x x m = m ^ 2 - 2 * x := by
  simp only [shortAffine, shortCurve, WeierstrassCurve.Affine.addX]
  ring

theorem shortAffine_addY_self (a b x y m : R) :
    (shortAffine a b).addY x x y m = m * (x - (m ^ 2 - 2 * x)) - y := by
  simp only [shortAffine, shortCurve, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX]
  ring

theorem shortAffine_nonsingular_neg {a b x y : R} (h : (shortAffine a b).Nonsingular x y) :
    (shortAffine a b).Nonsingular x (-y) := by
  have hneg := (shortAffine a b).nonsingular_neg x y |>.mpr h
  rwa [shortAffine_negY] at hneg

end BasicInvariants

section FieldHelpers

variable {F : Type*} [Field F]

/-- Helper: under `(2 : F) ≠ 0`, `y = -y ↔ y = 0`. -/
theorem eq_neg_iff_eq_zero {y : F} (h2 : (2 : F) ≠ 0) :
    y = -y ↔ y = 0 := by
  constructor
  · intro h
    have h2y : (2 : F) * y = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2y).resolve_left h2
  · intro h
    simp [h]

/-- Helper: under `(2 : F) ≠ 0`, `y = negY x y ↔ y = 0`. -/
theorem eq_shortAffine_negY_iff {a b x y : F} (h2 : (2 : F) ≠ 0) :
    y = (shortAffine a b).negY x y ↔ y = 0 := by
  rw [shortAffine_negY]
  exact eq_neg_iff_eq_zero h2

/-- Negation of an affine point on `shortAffine a b` negates the y-coordinate. -/
theorem shortAffine_neg_some {a b x y : F} (h : (shortAffine a b).Nonsingular x y) :
    -(WeierstrassCurve.Affine.Point.some (W' := shortAffine a b) x y h) =
      WeierstrassCurve.Affine.Point.some (W' := shortAffine a b) x (-y)
        (shortAffine_nonsingular_neg h) := by
  have hneg := WeierstrassCurve.Affine.Point.neg_some (W' := shortAffine a b) (h := h)
  rw [hneg]
  congr 1
  exact shortAffine_negY a b x y

/-- (4d) Explicit rational doubling x-coordinate formula in terms of `x` alone:
`((3 x² + a) / (2 y))² - 2 x = (x⁴ - 2 a x² - 8 b x + a²) / (4 (x³ + a x + b))`. -/
theorem doubleX_eq_rational_formula {a b x y : F} (h2 : (2 : F) ≠ 0) (hy : y ≠ 0)
    (heq : y ^ 2 = x ^ 3 + a * x + b) :
    doubleX a x y =
      (x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2) / (4 * (x ^ 3 + a * x + b)) := by
  have h4 : (4 : F) ≠ 0 := by
    have h4eq : (4 : F) = 2 * 2 := by ring
    rw [h4eq]
    exact mul_ne_zero h2 h2
  have h2y : (2 : F) * y ≠ 0 := mul_ne_zero h2 hy
  have h4y2 : (4 : F) * y ^ 2 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 2 hy)
  rw [← heq]
  unfold doubleX doubleSlope
  field_simp [h2, hy, h4, h2y, h4y2]
  rw [heq]
  ring

end FieldHelpers

section TwoTorsionAndDoubling

variable {F : Type*} [Field F] [DecidableEq F]

/-- (2a) Two-torsion criterion for an affine point `(x, y)`: `2 • P = 0 ↔ y = 0`. -/
theorem two_nsmul_some_eq_zero_iff {a b x y : F} (h2 : (2 : F) ≠ 0)
    (h : (shortAffine a b).Nonsingular x y) :
    2 • WeierstrassCurve.Affine.Point.some (W' := shortAffine a b) x y h = 0 ↔ y = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, shortAffine_neg_some h]
  constructor
  · intro heq
    have hy : y = -y := (WeierstrassCurve.Affine.Point.some.inj heq).2
    exact (eq_neg_iff_eq_zero h2).mp hy
  · intro hy
    subst hy
    simp

/-- (2b) Affine two-torsion points satisfy the cubic `x³ + a x + b = 0`. -/
theorem two_nsmul_some_cubic_eq_zero {a b x y : F} (h2 : (2 : F) ≠ 0)
    (h : (shortAffine a b).Nonsingular x y)
    (htor : 2 • WeierstrassCurve.Affine.Point.some (W' := shortAffine a b) x y h = 0) :
    x ^ 3 + a * x + b = 0 := by
  have hy : y = 0 := (two_nsmul_some_eq_zero_iff h2 h).mp htor
  have heq : y ^ 2 = x ^ 3 + a * x + b := (shortAffine_equation_iff a b x y).mp h.1
  rw [hy] at heq
  linear_combination -heq

/-- (2c) Full two-torsion criterion for every point `P : (shortAffine a b).Point`:
`2 • P = 0 ↔ P = 0 ∨ ∃ x h, P = .some x 0 h`. -/
theorem two_nsmul_eq_zero_iff {a b : F} (h2 : (2 : F) ≠ 0)
    (P : (shortAffine a b).Point) :
    2 • P = 0 ↔ P = 0 ∨ ∃ (x : F) (h : (shortAffine a b).Nonsingular x 0),
      P = WeierstrassCurve.Affine.Point.some x 0 h := by
  cases P with
  | zero =>
    constructor
    · intro _
      exact Or.inl rfl
    · intro _
      change 2 • (0 : (shortAffine a b).Point) = 0
      simp
  | some x y h =>
    constructor
    · intro htor
      have hy : y = 0 := (two_nsmul_some_eq_zero_iff h2 h).mp htor
      subst hy
      exact Or.inr ⟨x, h, rfl⟩
    · intro hor
      rcases hor with hzero | ⟨x', h', hsome⟩
      · exact absurd hzero (by simp)
      · have hy : y = 0 := (WeierstrassCurve.Affine.Point.some.inj hsome).2
        exact (two_nsmul_some_eq_zero_iff h2 h).mpr hy

/-- (2d) Equivalent `pointY` formulation of the two-torsion criterion:
`2 • P = 0 ↔ P = 0 ∨ pointY P = 0`. -/
theorem two_nsmul_eq_zero_iff_pointY {a b : F} (h2 : (2 : F) ≠ 0)
    (P : (shortAffine a b).Point) :
    2 • P = 0 ↔ P = 0 ∨ pointY P = 0 := by
  cases P with
  | zero =>
    constructor
    · intro _
      exact Or.inl rfl
    · intro _
      change 2 • (0 : (shortAffine a b).Point) = 0
      simp
  | some x y h =>
    constructor
    · intro htor
      exact Or.inr ((two_nsmul_some_eq_zero_iff h2 h).mp htor)
    · intro hor
      rcases hor with hzero | hy
      · exact absurd hzero (by simp)
      · exact (two_nsmul_some_eq_zero_iff h2 h).mpr hy

/-- (3) Tangent slope for `(x, y)` with `y ≠ 0` and `(2 : F) ≠ 0`:
`Affine.slope x x y y = (3 x² + a) / (2 y)`. -/
theorem shortAffine_double_slope {a b x y : F} (h2 : (2 : F) ≠ 0) (hy : y ≠ 0) :
    (shortAffine a b).slope x x y y = (3 * x ^ 2 + a) / (2 * y) := by
  have h2y : (2 : F) * y ≠ 0 := mul_ne_zero h2 hy
  have hy_neg : y ≠ -y := fun h => hy ((eq_neg_iff_eq_zero h2).mp h)
  simp only [WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY,
    shortAffine, shortCurve, ↓reduceIte, zero_mul, sub_zero, hy_neg]
  have hsub : y - -y = 2 * y := by ring
  rw [hsub]
  field_simp [h2y]
  ring

/-- (4a) Doubling x-coordinate formula:
`Affine.addX x x (Affine.slope x x y y) = ((3 x² + a) / (2 y))² - 2 x`. -/
theorem shortAffine_double_addX {a b x y : F} (h2 : (2 : F) ≠ 0) (hy : y ≠ 0) :
    (shortAffine a b).addX x x ((shortAffine a b).slope x x y y) =
      ((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x := by
  rw [shortAffine_double_slope h2 hy, shortAffine_addX_self]

/-- (4b) Doubling y-coordinate formula:
`Affine.addY x x y (Affine.slope x x y y) = λ (x - (λ² - 2 x)) - y`. -/
theorem shortAffine_double_addY {a b x y : F} (h2 : (2 : F) ≠ 0) (hy : y ≠ 0) :
    (shortAffine a b).addY x x y ((shortAffine a b).slope x x y y) =
      doubleY a x y := by
  rw [shortAffine_double_slope h2 hy, shortAffine_addY_self]
  rfl

/-- (4c) Full Mathlib group-doubling identification `2 • Point.some x y h` for `y ≠ 0`. -/
theorem two_nsmul_some_eq {a b x y : F} (h2 : (2 : F) ≠ 0) (hy : y ≠ 0)
    (h : (shortAffine a b).Nonsingular x y) :
    2 • WeierstrassCurve.Affine.Point.some (W' := shortAffine a b) x y h =
      WeierstrassCurve.Affine.Point.some (W' := shortAffine a b)
        (doubleX a x y)
        (doubleY a x y)
        (by
          have hyn : y ≠ (shortAffine a b).negY x y := by
            rw [shortAffine_negY]
            exact fun heq => hy ((eq_neg_iff_eq_zero h2).mp heq)
          have hns := (shortAffine a b).nonsingular_add h h (fun hc => hyn hc.2)
          rwa [shortAffine_double_addX h2 hy, shortAffine_double_addY h2 hy] at hns) := by
  have hyn : y ≠ (shortAffine a b).negY x y := by
    rw [shortAffine_negY]
    exact fun heq => hy ((eq_neg_iff_eq_zero h2).mp heq)
  rw [two_nsmul, WeierstrassCurve.Affine.Point.add_of_Y_ne (W := shortAffine a b)
    (h₁ := h) (h₂ := h) hyn]
  congr 1
  · exact shortAffine_double_addX h2 hy
  · exact shortAffine_double_addY h2 hy

end TwoTorsionAndDoubling

end ECDLP.T7721
