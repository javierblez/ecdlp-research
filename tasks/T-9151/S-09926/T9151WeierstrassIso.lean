import Mathlib.Tactic

/-!
# T-9151 (`ECDLP.R392.H2`): universal Weierstrass isomorphism to short form

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.
-/

namespace ECDLP.R392

/-- General Weierstrass equation. -/
def curveEq {R : Type*} [CommRing R] (a1 a2 a3 a4 a6 x y : R) : Prop :=
  y ^ 2 + a1 * x * y + a3 * y = x ^ 3 + a2 * x ^ 2 + a4 * x + a6

/-- `b_2 = a_1^2 + 4 a_2`. -/
def b2 {R : Type*} [CommRing R] (a1 a2 : R) : R := a1 ^ 2 + 4 * a2
/-- `b_4 = 2 a_4 + a_1 a_3`. -/
def b4 {R : Type*} [CommRing R] (a1 a3 a4 : R) : R := 2 * a4 + a1 * a3
/-- `b_6 = a_3^2 + 4 a_6`. -/
def b6 {R : Type*} [CommRing R] (a3 a6 : R) : R := a3 ^ 2 + 4 * a6
/-- `b_8`. -/
def b8 {R : Type*} [CommRing R] (a1 a2 a3 a4 a6 : R) : R :=
  a1 ^ 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ^ 2 - a4 ^ 2
/-- `c_4 = b_2^2 - 24 b_4`. -/
def c4 {R : Type*} [CommRing R] (a1 a2 a3 a4 : R) : R :=
  b2 a1 a2 ^ 2 - 24 * b4 a1 a3 a4
/-- `c_6 = -b_2^3 + 36 b_2 b_4 - 216 b_6`. -/
def c6 {R : Type*} [CommRing R] (a1 a2 a3 a4 a6 : R) : R :=
  -b2 a1 a2 ^ 3 + 36 * b2 a1 a2 * b4 a1 a3 a4 - 216 * b6 a3 a6
/-- `Delta = -b_2^2 b_8 - 8 b_4^3 - 27 b_6^2 + 9 b_2 b_4 b_6`. -/
def Delta {R : Type*} [CommRing R] (a1 a2 a3 a4 a6 : R) : R :=
  -b2 a1 a2 ^ 2 * b8 a1 a2 a3 a4 a6 - 8 * b4 a1 a3 a4 ^ 3 -
    27 * b6 a3 a6 ^ 2 + 9 * b2 a1 a2 * b4 a1 a3 a4 * b6 a3 a6

/-- Short `X` coordinate `36 x + 3 b_2`. -/
def shortX {R : Type*} [CommRing R] (a1 a2 x : R) : R :=
  36 * x + 3 * b2 a1 a2

/-- Short `Y` coordinate `108 (2 y + a_1 x + a_3)`. -/
def shortY {R : Type*} [CommRing R] (a1 a3 x y : R) : R :=
  108 * (2 * y + a1 * x + a3)

/-- **`ECDLP.R392.H2`**: over any commutative ring, the map
`(X,Y) = (36x + 3 b_2, 108(2y + a_1 x + a_3))` sends the general
Weierstrass equation to `Y^2 = X^3 - 27 c_4 X - 54 c_6`, and the short
Weierstrass discriminant is `6^12 Delta`. -/
theorem H2 {R : Type*} [CommRing R] (a1 a2 a3 a4 a6 x y : R)
    (h : curveEq a1 a2 a3 a4 a6 x y) :
    let X := shortX a1 a2 x
    let Y := shortY a1 a3 x y
    Y ^ 2 = X ^ 3 - 27 * c4 a1 a2 a3 a4 * X - 54 * c6 a1 a2 a3 a4 a6 ∧
    6 ^ 12 * Delta a1 a2 a3 a4 a6 =
      -16 * (4 * (-27 * c4 a1 a2 a3 a4) ^ 3 +
        27 * (-54 * c6 a1 a2 a3 a4 a6) ^ 2) := by
  constructor
  · have hfac :
        shortY a1 a3 x y ^ 2 -
          (shortX a1 a2 x ^ 3 - 27 * c4 a1 a2 a3 a4 * shortX a1 a2 x -
            54 * c6 a1 a2 a3 a4 a6) =
        46656 * (y ^ 2 + a1 * x * y + a3 * y -
          (x ^ 3 + a2 * x ^ 2 + a4 * x + a6)) := by
      unfold shortY shortX c4 c6 b2 b4 b6
      ring
    have hzero : y ^ 2 + a1 * x * y + a3 * y -
        (x ^ 3 + a2 * x ^ 2 + a4 * x + a6) = 0 := by
      unfold curveEq at h
      linear_combination h
    rw [hzero, mul_zero] at hfac
    exact sub_eq_zero.mp hfac
  · unfold Delta c4 c6 b2 b4 b6 b8
    ring

end ECDLP.R392
