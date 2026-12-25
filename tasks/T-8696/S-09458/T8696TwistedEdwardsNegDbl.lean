import Mathlib.Tactic

/-!
# T-8696 (`ECDLP.R378.H3`): twisted Edwards negation and d-independent doubling

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R378`.  For `(x,y)` on `a*x^2+y^2 = 1+d*x^2*y^2`:
- the unified sum `(x,y) + (-x,y)` has `X3=0`, `Y3 = D- = 1 + d*x^2*y^2`,
  and normalized coordinates `(0,1)`;
- the unified doubling denominators equal the d-independent expressions
  `1 + d*x^2*y^2 = a*x^2 + y^2` and `1 - d*x^2*y^2 = 2 - a*x^2 - y^2`.
-/

namespace ECDLP.R378

/-- Unified twisted Edwards addition x-numerator. -/
def edAddX {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  x1 * y2 + y1 * x2

/-- Unified twisted Edwards addition y-numerator. -/
def edAddY {R : Type*} [CommRing R] (a x1 y1 x2 y2 : R) : R :=
  y1 * y2 - a * x1 * x2

/-- Unified plus denominator. -/
def edDp {R : Type*} [CommRing R] (d x1 y1 x2 y2 : R) : R :=
  1 + d * x1 * x2 * y1 * y2

/-- Unified minus denominator. -/
def edDm {R : Type*} [CommRing R] (d x1 y1 x2 y2 : R) : R :=
  1 - d * x1 * x2 * y1 * y2

/-- Twisted Edwards curve equation. -/
def EdCurve {R : Type*} [CommRing R] (a d x y : R) : Prop :=
  a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2

/-- Unified addition with the negation `(-x, y)` gives `X3 = 0` and
`Y3 = 1 + d*x^2*y^2 = D-`, hence affine `(0, 1)` when denominators vanish
nowhere. -/
theorem neg_add_collapse {K : Type*} [Field K] (a d x y : K)
    (h : EdCurve a d x y)
    (_hDp : edDp d x y (-x) y ≠ 0) (hDm : edDm d x y (-x) y ≠ 0) :
    edAddX x y (-x) y = 0 ∧
    edAddY a x y (-x) y = edDm d x y (-x) y ∧
    edAddX x y (-x) y / edDp d x y (-x) y = 0 ∧
    edAddY a x y (-x) y / edDm d x y (-x) y = 1 := by
  unfold EdCurve at h
  have hY : edAddY a x y (-x) y = edDm d x y (-x) y := by
    unfold edAddY edDm
    linear_combination h
  have hX : edAddX x y (-x) y = 0 := by
    unfold edAddX
    ring
  refine ⟨hX, hY, ?_, ?_⟩
  · rw [hX]
    ring
  · rw [hY]
    field_simp [hDm]

/-- Unified doubling `(x,y)+(x,y)` has `X = 2xy`, `Y = y^2 - a*x^2`,
and denominators `D+ = 1+d*x^2*y^2 = a*x^2+y^2`,
`D- = 1-d*x^2*y^2 = 2-a*x^2-y^2`. -/
theorem doubling_denominators {R : Type*} [CommRing R] (a d x y : R)
    (h : EdCurve a d x y) :
    edAddX x y x y = 2 * x * y ∧
    edAddY a x y x y = y ^ 2 - a * x ^ 2 ∧
    edDp d x y x y = 1 + d * x ^ 2 * y ^ 2 ∧
    edDm d x y x y = 1 - d * x ^ 2 * y ^ 2 ∧
    (1 + d * x ^ 2 * y ^ 2) = a * x ^ 2 + y ^ 2 ∧
    (1 - d * x ^ 2 * y ^ 2) = 2 - a * x ^ 2 - y ^ 2 := by
  unfold EdCurve at h
  refine ⟨by unfold edAddX; ring, by unfold edAddY; ring,
    by unfold edDp; ring, by unfold edDm; ring, ?_, ?_⟩
  · linear_combination -h
  · linear_combination h

/-- d-independent doubling x-coordinate. -/
def edDoubleXD {K : Type*} [Field K] (a x y : K) : K :=
  2 * x * y / (a * x ^ 2 + y ^ 2)

/-- d-independent doubling y-coordinate. -/
def edDoubleYD {K : Type*} [Field K] (a x y : K) : K :=
  (y ^ 2 - a * x ^ 2) / (2 - a * x ^ 2 - y ^ 2)

/-- The unified doubling coordinates equal the d-independent formulas. -/
theorem doubling_d_independent {K : Type*} [Field K] (a d x y : K)
    (h : EdCurve a d x y)
    (_hDp : a * x ^ 2 + y ^ 2 ≠ 0)
    (hDm : 2 - a * x ^ 2 - y ^ 2 ≠ 0) :
    edAddX x y x y / edDp d x y x y = edDoubleXD a x y ∧
    edAddY a x y x y / edDm d x y x y = edDoubleYD a x y := by
  have hd := doubling_denominators a d x y h
  refine ⟨?_, ?_⟩
  · rw [hd.1, hd.2.2.1, hd.2.2.2.2.1]
    unfold edDoubleXD
    field_simp [_hDp]
  · rw [hd.2.1, hd.2.2.2.1, hd.2.2.2.2.2]
    unfold edDoubleYD
    field_simp [hDm]

/-- **T-8696 target theorem `ECDLP.R378.H3`**: packaged negation collapse,
denominator simplification, and d-independent doubling equivalence. -/
theorem H3 {K : Type*} [Field K] (a d x y : K)
    (h : EdCurve a d x y)
    (hDpNeg : edDp d x y (-x) y ≠ 0) (hDmNeg : edDm d x y (-x) y ≠ 0)
    (hDp : a * x ^ 2 + y ^ 2 ≠ 0)
    (hDm : 2 - a * x ^ 2 - y ^ 2 ≠ 0) :
    (edAddX x y (-x) y = 0 ∧
      edAddY a x y (-x) y = edDm d x y (-x) y ∧
      edAddX x y (-x) y / edDp d x y (-x) y = 0 ∧
      edAddY a x y (-x) y / edDm d x y (-x) y = 1) ∧
    (1 + d * x ^ 2 * y ^ 2 = a * x ^ 2 + y ^ 2 ∧
      1 - d * x ^ 2 * y ^ 2 = 2 - a * x ^ 2 - y ^ 2) ∧
    (edAddX x y x y / edDp d x y x y = edDoubleXD a x y ∧
      edAddY a x y x y / edDm d x y x y = edDoubleYD a x y) := by
  have hneg := neg_add_collapse a d x y h hDpNeg hDmNeg
  have hd := doubling_denominators a d x y h
  have hdi := doubling_d_independent a d x y h hDp hDm
  exact ⟨hneg, ⟨hd.2.2.2.2.1, hd.2.2.2.2.2⟩, hdi⟩

end ECDLP.R378
