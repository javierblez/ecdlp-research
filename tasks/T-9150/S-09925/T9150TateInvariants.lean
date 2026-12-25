import Mathlib.Tactic

/-!
# T-9150 (`ECDLP.R392.H1`): Tate's universal identities

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.
-/

namespace ECDLP.R392

/-- `b_2 = a_1^2 + 4 a_2`. -/
def b2 {R : Type*} [CommRing R] (a1 a2 : R) : R := a1 ^ 2 + 4 * a2
/-- `b_4 = 2 a_4 + a_1 a_3`. -/
def b4 {R : Type*} [CommRing R] (a1 a3 a4 : R) : R := 2 * a4 + a1 * a3
/-- `b_6 = a_3^2 + 4 a_6`. -/
def b6 {R : Type*} [CommRing R] (a3 a6 : R) : R := a3 ^ 2 + 4 * a6
/-- `b_8 = a_1^2 a_6 + 4 a_2 a_6 - a_1 a_3 a_4 + a_2 a_3^2 - a_4^2`. -/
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

/-- **`ECDLP.R392.H1`**: over any commutative ring, Tate's invariants
satisfy `4 b_8 = b_2 b_6 - b_4^2` and `1728 Delta = c_4^3 - c_6^2`. -/
theorem H1 {R : Type*} [CommRing R] (a1 a2 a3 a4 a6 : R) :
    4 * b8 a1 a2 a3 a4 a6 =
        b2 a1 a2 * b6 a3 a6 - b4 a1 a3 a4 ^ 2 ∧
    1728 * Delta a1 a2 a3 a4 a6 =
        c4 a1 a2 a3 a4 ^ 3 - c6 a1 a2 a3 a4 a6 ^ 2 := by
  constructor
  · unfold b8 b2 b6 b4; ring
  · unfold Delta c4 c6 b2 b4 b6 b8; ring

end ECDLP.R392
