import Mathlib.Tactic

namespace ECDLP.R324

section TwistedEdwards

variable {F : Type*} [Field F]

/-- Twisted Edwards curve equation `a x^2 + y^2 = 1 + d x^2 y^2`. -/
def CurveEq (a d x y : F) : Prop :=
  a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2

/-- Numerator of the unified twisted-Edwards x-coordinate. -/
def addXNum (x1 y1 x2 y2 : F) : F :=
  x1 * y2 + y1 * x2

/-- Numerator of the unified twisted-Edwards y-coordinate. -/
def addYNum (a x1 y1 x2 y2 : F) : F :=
  y1 * y2 - a * x1 * x2

/-- Denominator of the unified x-coordinate. -/
def addXDen (d x1 y1 x2 y2 : F) : F :=
  1 + d * x1 * x2 * y1 * y2

/-- Denominator of the unified y-coordinate. -/
def addYDen (d x1 y1 x2 y2 : F) : F :=
  1 - d * x1 * x2 * y1 * y2

/-- Unified twisted-Edwards x-coordinate. -/
def addX (d x1 y1 x2 y2 : F) : F :=
  addXNum x1 y1 x2 y2 / addXDen d x1 y1 x2 y2

/-- Unified twisted-Edwards y-coordinate. -/
def addY (a d x1 y1 x2 y2 : F) : F :=
  addYNum a x1 y1 x2 y2 / addYDen d x1 y1 x2 y2

/-- Closure of the unified twisted-Edwards addition law: if both inputs lie
on `a x^2 + y^2 = 1 + d x^2 y^2` and both denominators are nonzero, the
rational sum lies on the same curve. -/
theorem H1 (a d x1 y1 x2 y2 : F)
    (h1 : CurveEq a d x1 y1) (h2 : CurveEq a d x2 y2)
    (hx : addXDen d x1 y1 x2 y2 ≠ 0)
    (hy : addYDen d x1 y1 x2 y2 ≠ 0) :
    CurveEq a d (addX d x1 y1 x2 y2) (addY a d x1 y1 x2 y2) := by
  unfold CurveEq at h1 h2 ⊢
  unfold addX addY addXNum addYNum
  field_simp [hx, hy]
  unfold addXDen addYDen
  linear_combination
    (-a^2*d*x1^2*x2^4*y2^2 - 2*a^2*x2^4*y2^2 + a^2*x2^4 +
      a*d^2*x1^2*x2^4*y2^4 - a*d*x1^2*x2^2*y2^4 -
      a*d*x2^4*y1^2*y2^2 + 2*a*d*x2^4*y2^4 - 2*a*x2^2*y2^4 +
      4*a*x2^2*y2^2 + d^3*x1^2*x2^4*y1^2*y2^4 +
      d^2*x2^4*y1^2*y2^4 - d^2*x2^4*y2^4 -
      d*x2^2*y1^2*y2^4 - 2*d*x2^2*y2^2 + y2^4) * h1 +
    (a^2*d*x1^4*x2^2*y2^2 + 2*a^2*x1^2*x2^2*y2^2 -
      a^2*x1^2*x2^2 - 2*a*d*x1^2*x2^2*y2^2 - a*x1^2*y2^2 +
      2*a*x2^2*y1^2*y2^2 - a*x2^2*y1^2 - 2*a*x2^2*y2^2 +
      a*x2^2 + d*x2^2*y1^4*y2^2 - 2*d*x2^2*y1^2*y2^2 +
      d*x2^2*y2^2 - y1^2*y2^2 + y2^2 + 1) * h2

/-- Commutativity of the unified twisted-Edwards law (when defined). -/
theorem addX_comm (d x1 y1 x2 y2 : F) :
    addX d x1 y1 x2 y2 = addX d x2 y2 x1 y1 := by
  unfold addX addXDen addXNum
  ring

theorem addY_comm (a d x1 y1 x2 y2 : F) :
    addY a d x1 y1 x2 y2 = addY a d x2 y2 x1 y1 := by
  unfold addY addYDen addYNum
  ring

end TwistedEdwards

end ECDLP.R324
