import Mathlib.Tactic

/-!
# T-9106 (`ECDLP.R388.H2`): discriminant of general Semaev `f_3`

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.
-/

namespace ECDLP.R388

/-- General Semaev third summation polynomial for `y^2 = x^3 + a*x + b`. -/
def f3 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 -
    2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3 +
    (x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2)

/-- Curve membership predicate `y^2 = x^3 + a*x + b`. -/
def onCurve {R : Type*} [CommRing R] (a b x y : R) : Prop :=
  y ^ 2 = x ^ 3 + a * x + b

/-- Quadratic discriminant of `f3` as a polynomial in `x3`. -/
def f3Disc {R : Type*} [CommRing R] (a b x1 x2 : R) : R :=
  (2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b)) ^ 2 -
    4 * (x1 - x2) ^ 2 * ((x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2))

/-- **`ECDLP.R388.H2`**: the discriminant of `f3` in `x3` equals
`16*(x1^3+a*x1+b)*(x2^3+a*x2+b)`; for curve points this equals
`16*y1^2*y2^2`. -/
theorem H2 {R : Type*} [CommRing R] :
    (∀ (a b x1 x2 : R),
      f3Disc a b x1 x2 =
        16 * (x1 ^ 3 + a * x1 + b) * (x2 ^ 3 + a * x2 + b)) ∧
    (∀ (a b x1 y1 x2 y2 : R),
      onCurve a b x1 y1 → onCurve a b x2 y2 →
      f3Disc a b x1 x2 = 16 * y1 ^ 2 * y2 ^ 2) := by
  constructor
  · intro a b x1 x2
    unfold f3Disc
    ring
  · intro a b x1 y1 x2 y2 h1 h2
    unfold onCurve at h1 h2
    unfold f3Disc
    rw [h1, h2]
    ring

end ECDLP.R388
