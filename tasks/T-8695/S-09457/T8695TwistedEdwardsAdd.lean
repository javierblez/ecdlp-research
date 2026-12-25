import Mathlib.Tactic

/-!
# T-8695 (`ECDLP.R378.H2`): unified twisted Edwards addition preserves the curve

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R378`.  For points `(x1,y1)` and `(x2,y2)` on
`a*x^2 + y^2 = 1 + d*x^2*y^2`, the unified addition numerators
`X3 = x1*y2 + y1*x2`, `Y3 = y1*y2 - a*x1*x2`,
`D+ = 1 + d*x1*x2*y1*y2`, `D- = 1 - d*x1*x2*y1*y2` satisfy
`a*X3^2*D-^2 + Y3^2*D+^2 = D+^2*D-^2 + d*X3^2*Y3^2` over any commutative ring.
-/

namespace ECDLP.R378

/-- Unified twisted Edwards addition x-numerator. -/
def edAddX {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  x1 * y2 + y1 * x2

/-- Unified twisted Edwards addition y-numerator. -/
def edAddY {R : Type*} [CommRing R] (a x1 y1 x2 y2 : R) : R :=
  y1 * y2 - a * x1 * x2

/-- Unified twisted Edwards addition plus denominator `1 + d*x1*x2*y1*y2`. -/
def edDp {R : Type*} [CommRing R] (d x1 y1 x2 y2 : R) : R :=
  1 + d * x1 * x2 * y1 * y2

/-- Unified twisted Edwards addition minus denominator `1 - d*x1*x2*y1*y2`. -/
def edDm {R : Type*} [CommRing R] (d x1 y1 x2 y2 : R) : R :=
  1 - d * x1 * x2 * y1 * y2

/-- Twisted Edwards curve equation `a*x^2 + y^2 = 1 + d*x^2*y^2`. -/
def EdCurve {R : Type*} [CommRing R] (a d x y : R) : Prop :=
  a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2

/-- Unified addition preserves the twisted Edwards curve equation. -/
theorem edwards_add_curve_preservation {R : Type*} [CommRing R]
    (a d x1 y1 x2 y2 : R)
    (h1 : EdCurve a d x1 y1) (h2 : EdCurve a d x2 y2) :
    a * (edAddX x1 y1 x2 y2) ^ 2 * (edDm d x1 y1 x2 y2) ^ 2 +
        (edAddY a x1 y1 x2 y2) ^ 2 * (edDp d x1 y1 x2 y2) ^ 2 =
      (edDp d x1 y1 x2 y2) ^ 2 * (edDm d x1 y1 x2 y2) ^ 2 +
        d * (edAddX x1 y1 x2 y2) ^ 2 * (edAddY a x1 y1 x2 y2) ^ 2 := by
  unfold EdCurve at h1 h2
  unfold edAddX edAddY edDp edDm
  linear_combination
    (y2 ^ 4 + a ^ 2 * x2 ^ 4 - d ^ 2 * x2 ^ 4 * y2 ^ 4 +
      (-2) * a * x2 ^ 2 * y2 ^ 4 + (-2) * d * x2 ^ 2 * y2 ^ 2 +
      (-2) * a ^ 2 * x2 ^ 4 * y2 ^ 2 + 4 * a * x2 ^ 2 * y2 ^ 2 +
      d ^ 2 * x2 ^ 4 * y1 ^ 2 * y2 ^ 4 - d * x2 ^ 2 * y1 ^ 2 * y2 ^ 4 +
      2 * a * d * x2 ^ 4 * y2 ^ 4 + a * d ^ 2 * x1 ^ 2 * x2 ^ 4 * y2 ^ 4 +
      d ^ 3 * x1 ^ 2 * x2 ^ 4 * y1 ^ 2 * y2 ^ 4 -
      a * d * x1 ^ 2 * x2 ^ 2 * y2 ^ 4 -
      a * d * x2 ^ 4 * y1 ^ 2 * y2 ^ 2 -
      d * a ^ 2 * x1 ^ 2 * x2 ^ 4 * y2 ^ 2) * h1 +
    (1 + y2 ^ 2 + a * x2 ^ 2 - y1 ^ 2 * y2 ^ 2 +
      d * x2 ^ 2 * y2 ^ 2 - a * x1 ^ 2 * y2 ^ 2 -
      a * x2 ^ 2 * y1 ^ 2 - a ^ 2 * x1 ^ 2 * x2 ^ 2 +
      (-2) * a * x2 ^ 2 * y2 ^ 2 + d * x2 ^ 2 * y1 ^ 4 * y2 ^ 2 +
      (-2) * d * x2 ^ 2 * y1 ^ 2 * y2 ^ 2 +
      2 * a * x2 ^ 2 * y1 ^ 2 * y2 ^ 2 +
      2 * a ^ 2 * x1 ^ 2 * x2 ^ 2 * y2 ^ 2 +
      d * a ^ 2 * x1 ^ 4 * x2 ^ 2 * y2 ^ 2 +
      (-2) * a * d * x1 ^ 2 * x2 ^ 2 * y2 ^ 2) * h2

/-- **T-8695 target theorem `ECDLP.R378.H2`**. -/
theorem H2 {R : Type*} [CommRing R] (a d x1 y1 x2 y2 : R)
    (h1 : EdCurve a d x1 y1) (h2 : EdCurve a d x2 y2) :
    a * (edAddX x1 y1 x2 y2) ^ 2 * (edDm d x1 y1 x2 y2) ^ 2 +
        (edAddY a x1 y1 x2 y2) ^ 2 * (edDp d x1 y1 x2 y2) ^ 2 =
      (edDp d x1 y1 x2 y2) ^ 2 * (edDm d x1 y1 x2 y2) ^ 2 +
        d * (edAddX x1 y1 x2 y2) ^ 2 * (edAddY a x1 y1 x2 y2) ^ 2 :=
  edwards_add_curve_preservation a d x1 y1 x2 y2 h1 h2

end ECDLP.R378
