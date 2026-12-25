import Mathlib.Tactic

/-!
# T-8801 (`ECDLP.R382.H2`): Jacobi quartic fast doubling and negation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R382`.

For the Jacobi quartic `J_a : y^2 = x^4 + 2*a*x^2 + 1` (d = 1):
- `jqX3`, `jqY3`, `jqDen` are the cleared Billet-Joye unified addition
  coordinates/numerator/denominator;
- specializing to `P1 = P2 = (x,y)` gives `jqX3 x y x y = 2*x*y` and
  `jqY3 a x y x y = 2*y^2*(1+x^4) - (1-x^4)^2`;
- the fast doubling point satisfies the weighted projective curve equation
  `Y_d^2 = X_d^4 + 2*a*X_d^2*D^2 + D^4` with `D = 1 - x^4`;
- specializing to `P2 = (-x,y)` gives `jqX3 x y (-x) y = 0` and
  `jqY3 a x y (-x) y = (jqDen x (-x))^2`, the cleared neutral element.
-/

namespace ECDLP.R382

/-- Cleared Billet-Joye addition x-numerator `X3 = x1*y2 + y1*x2`. -/
def jqX3 {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  x1 * y2 + y1 * x2

/-- Cleared Billet-Joye addition denominator `D = 1 - x1^2*x2^2`. -/
def jqDen {R : Type*} [CommRing R] (x1 x2 : R) : R :=
  1 - x1 ^ 2 * x2 ^ 2

/-- Cleared Billet-Joye addition y-numerator for `d = 1`. -/
def jqY3 {R : Type*} [CommRing R] (a x1 y1 x2 y2 : R) : R :=
  (y1 * y2 + 2 * a * x1 * x2) * (1 + x1 ^ 2 * x2 ^ 2) +
    2 * x1 * x2 * (x1 ^ 2 + x2 ^ 2)

/-- Fast doubling x-coordinate numerator `X_d = 2*x*y`. -/
def fastDblX {R : Type*} [CommRing R] (x y : R) : R :=
  2 * x * y

/-- Fast doubling denominator `D = 1 - x^4`. -/
def fastDblD {R : Type*} [CommRing R] (x : R) : R :=
  1 - x ^ 4

/-- Fast doubling y-coordinate numerator
`Y_d = 2*y^2*(1+x^4) - (1-x^4)^2`. -/
def fastDblY {R : Type*} [CommRing R] (_a _x y : R) : R :=
  2 * y ^ 2 * (1 + _x ^ 4) - (1 - _x ^ 4) ^ 2

/-- Self-addition x-numerator equals `2*x*y`. -/
theorem jqX3_self {R : Type*} [CommRing R] (x y : R) :
    jqX3 x y x y = fastDblX x y := by
  simp only [jqX3, fastDblX]
  ring

/-- On the curve, the self-addition y-numerator equals the fast doubling
formula `2*y^2*(1+x^4) - (1-x^4)^2`. -/
theorem jqY3_self_eq_fast {R : Type*} [CommRing R] (a x y : R)
    (hcurve : y ^ 2 = x ^ 4 + 2 * a * x ^ 2 + 1) :
    jqY3 a x y x y = fastDblY a x y := by
  simp only [jqY3, fastDblY]
  linear_combination (-(x ^ 4 + 1)) * hcurve

/-- Under the curve equation, the fast doubling point satisfies the weighted
projective Jacobi quartic equation
`Y_d^2 = X_d^4 + 2*a*X_d^2*D^2 + D^4` with `D = 1 - x^4`. -/
theorem fast_dbl_preserves {R : Type*} [CommRing R] (a x y : R)
    (hcurve : y ^ 2 = x ^ 4 + 2 * a * x ^ 2 + 1) :
    (fastDblY a x y) ^ 2 =
      (fastDblX x y) ^ 4 +
        2 * a * (fastDblX x y) ^ 2 * (fastDblD x) ^ 2 +
        (fastDblD x) ^ 4 := by
  simp only [fastDblY, fastDblX, fastDblD]
  linear_combination 4 * y ^ 2 * (x ^ 4 - 1) ^ 2 * hcurve

/-- Negation specialization `P2 = (-x, y)` gives x-numerator `X3 = 0`. -/
theorem jqX3_neg {R : Type*} [CommRing R] (x y : R) :
    jqX3 x y (-x) y = 0 := by
  simp only [jqX3]
  ring

/-- Negation specialization `P2 = (-x, y)` gives y-numerator `Y3 = D^2`,
the cleared neutral element `(0 : 1 : 1)`. -/
theorem jqY3_neg_eq_den_sq {R : Type*} [CommRing R] (a x y : R)
    (hcurve : y ^ 2 = x ^ 4 + 2 * a * x ^ 2 + 1) :
    jqY3 a x y (-x) y = (jqDen x (-x)) ^ 2 := by
  simp only [jqY3, jqDen]
  linear_combination (x ^ 4 + 1) * hcurve

/-- **T-8801 target theorem `ECDLP.R382.H2`**. -/
theorem H2 {R : Type*} [CommRing R] (a x y : R)
    (hcurve : y ^ 2 = x ^ 4 + 2 * a * x ^ 2 + 1) :
    jqX3 x y x y = fastDblX x y ∧
      jqY3 a x y x y = fastDblY a x y ∧
      (fastDblY a x y) ^ 2 =
        (fastDblX x y) ^ 4 +
          2 * a * (fastDblX x y) ^ 2 * (fastDblD x) ^ 2 +
          (fastDblD x) ^ 4 ∧
      jqX3 x y (-x) y = 0 ∧
      jqY3 a x y (-x) y = (jqDen x (-x)) ^ 2 := by
  exact ⟨jqX3_self x y,
    jqY3_self_eq_fast a x y hcurve,
    fast_dbl_preserves a x y hcurve,
    jqX3_neg x y,
    jqY3_neg_eq_den_sq a x y hcurve⟩

/-- Affine neutral-element consequence over a field: when the negation
denominator is nonzero, the affine result is exactly `(0,1)`. -/
theorem jqAdd_neg_affine {F : Type*} [Field F] (a x y : F)
    (hcurve : y ^ 2 = x ^ 4 + 2 * a * x ^ 2 + 1)
    (hD : jqDen x (-x) ≠ 0) :
    (jqX3 x y (-x) y / jqDen x (-x),
      jqY3 a x y (-x) y / (jqDen x (-x)) ^ 2) = (0, 1) := by
  apply Prod.ext
  · simp only [jqX3_neg, zero_div]
  · rw [jqY3_neg_eq_den_sq a x y hcurve]
    field_simp [hD]

end ECDLP.R382
