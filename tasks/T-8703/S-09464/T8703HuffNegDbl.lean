import Mathlib.Tactic

/-!
# T-8703 (`ECDLP.R379.H2`): Huff negation collapse and doubling preservation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R379`.

Huff curve `H_{a,b}: a*x*(y^2-1) = b*y*(x^2-1)`.
Unified addition numerators with `(x1,y1)+(x2,y2)`:
  X3 = (x1+x2)*(1+y1*y2), Dx = (1+x1*x2)*(1-y1*y2)
  Y3 = (y1+y2)*(1+x1*x2), Dy = (1-x1*x2)*(1+y1*y2)
with affine `(X3/Dx, Y3/Dy)`.
- Negation `(-x,-y)`: `X3 = 0`, `Y3 = 0`, hence `(x,y)+(-x,-y) = (0,0)`.
- Doubling `(x2,y2)` has `X2 = 2*x*(1+y^2)`, `Dx2 = (1+x^2)*(1-y^2)`,
  `Y2 = 2*y*(1+x^2)`, `Dy2 = (1-x^2)*(1+y^2)` and preserves `H_{a,b}`.
-/

namespace ECDLP.R379

/-- Huff curve equation `a*x*(y^2-1) = b*y*(x^2-1)`. -/
def HuffCurve {R : Type*} [CommRing R] (a b x y : R) : Prop :=
  a * x * (y ^ 2 - 1) = b * y * (x ^ 2 - 1)

/-- Unified Huff addition x-numerator. -/
def huffAddX {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (x1 + x2) * (1 + y1 * y2)

/-- Unified Huff addition x-denominator. -/
def huffAddDx {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (1 + x1 * x2) * (1 - y1 * y2)

/-- Unified Huff addition y-numerator. -/
def huffAddY {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (y1 + y2) * (1 + x1 * x2)

/-- Unified Huff addition y-denominator. -/
def huffAddDy {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (1 - x1 * x2) * (1 + y1 * y2)

/-- Unified Huff doubling x-numerator. -/
def huffDblX {R : Type*} [CommRing R] (x y : R) : R :=
  2 * x * (1 + y ^ 2)

/-- Unified Huff doubling x-denominator. -/
def huffDblDx {R : Type*} [CommRing R] (x y : R) : R :=
  (1 + x ^ 2) * (1 - y ^ 2)

/-- Unified Huff doubling y-numerator. -/
def huffDblY {R : Type*} [CommRing R] (x y : R) : R :=
  2 * y * (1 + x ^ 2)

/-- Unified Huff doubling y-denominator. -/
def huffDblDy {R : Type*} [CommRing R] (x y : R) : R :=
  (1 - x ^ 2) * (1 + y ^ 2)

/-- Negation `(-x,-y)` gives zero numerators in unified Huff addition. -/
theorem huff_neg_add_numerators {R : Type*} [CommRing R] (x y : R) :
    huffAddX x y (-x) (-y) = 0 ∧ huffAddY x y (-x) (-y) = 0 := by
  unfold huffAddX huffAddY
  constructor <;> ring

/-- Affine negation collapse: `(x,y)+(-x,-y) = (0,0)` when denominators
are nonzero. -/
theorem huff_neg_add_collapse {K : Type*} [Field K] (x y : K)
    (_hDx : huffAddDx x y (-x) (-y) ≠ 0)
    (_hDy : huffAddDy x y (-x) (-y) ≠ 0) :
    huffAddX x y (-x) (-y) / huffAddDx x y (-x) (-y) = 0 ∧
      huffAddY x y (-x) (-y) / huffAddDy x y (-x) (-y) = 0 := by
  have h := huff_neg_add_numerators x y
  refine ⟨?_, ?_⟩
  · rw [h.1]
    simp
  · rw [h.2]
    simp

/-- Cleared-denominator doubling preserves the Huff curve equation
over any commutative ring. -/
theorem huff_dbl_cleared_curve {R : Type*} [CommRing R] (a b x y : R)
    (h : HuffCurve a b x y) :
    a * huffDblX x y * huffDblDx x y *
        (huffDblY x y ^ 2 - huffDblDy x y ^ 2) =
      b * huffDblY x y * huffDblDy x y *
        (huffDblX x y ^ 2 - huffDblDx x y ^ 2) := by
  unfold HuffCurve at h
  unfold huffDblX huffDblDx huffDblY huffDblDy
  linear_combination
    (2 * (x ^ 2 + 1) * (y ^ 2 + 1) * (x * y - x - y - 1) *
      (x * y - x + y + 1) * (x * y + x - y + 1) *
      (x * y + x + y - 1)) * h

/-- Affine unified doubling preserves the Huff curve equation. -/
theorem huff_dbl_curve_affine {K : Type*} [Field K] (a b x y : K)
    (h : HuffCurve a b x y)
    (hDx : huffDblDx x y ≠ 0) (hDy : huffDblDy x y ≠ 0) :
    HuffCurve a b (huffDblX x y / huffDblDx x y)
      (huffDblY x y / huffDblDy x y) := by
  have hc := huff_dbl_cleared_curve a b x y h
  unfold HuffCurve at ⊢
  field_simp [hDx, hDy]
  linear_combination hc

/-- **T-8703 target theorem `ECDLP.R379.H2`**: negation collapse and
doubling preservation of the Huff curve. -/
theorem H2 {K : Type*} [Field K] (a b x y : K)
    (h : HuffCurve a b x y)
    (hNegDx : huffAddDx x y (-x) (-y) ≠ 0)
    (hNegDy : huffAddDy x y (-x) (-y) ≠ 0)
    (hDx : huffDblDx x y ≠ 0) (hDy : huffDblDy x y ≠ 0) :
    (huffAddX x y (-x) (-y) / huffAddDx x y (-x) (-y) = 0 ∧
      huffAddY x y (-x) (-y) / huffAddDy x y (-x) (-y) = 0) ∧
    HuffCurve a b (huffDblX x y / huffDblDx x y)
      (huffDblY x y / huffDblDy x y) := by
  have hneg := huff_neg_add_collapse x y hNegDx hNegDy
  have hdbl := huff_dbl_curve_affine a b x y h hDx hDy
  exact ⟨hneg, hdbl⟩

end ECDLP.R379
