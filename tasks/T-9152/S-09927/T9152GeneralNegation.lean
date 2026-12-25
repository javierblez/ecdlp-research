import Mathlib.Tactic

/-!
# T-9152 (`ECDLP.R392.H3`): general Weierstrass negation and short specialization

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.
-/

namespace ECDLP.R392

/-- General Weierstrass curve equation
`y^2 + a1*x*y + a3*y = x^3 + a2*x^2 + a4*x + a6`. -/
def curveEq {R : Type*} [CommRing R] (a1 a2 a3 a4 a6 x y : R) : Prop :=
  y ^ 2 + a1 * x * y + a3 * y = x ^ 3 + a2 * x ^ 2 + a4 * x + a6

/-- General Weierstrass negation map `(x,y) -> (x, -y - a1*x - a3)`. -/
def negY {R : Type*} [CommRing R] (a1 a3 x y : R) : R :=
  -y - a1 * x - a3

/-- The short-Weierstrass `Y` coordinate of the universal isomorphism. -/
def shortY {R : Type*} [CommRing R] (a1 a3 x y : R) : R :=
  108 * (2 * y + a1 * x + a3)

/-- `b_2 = a_1^2 + 4 a_2`, `b_4 = 2 a_4 + a_1 a_3`, `b_6 = a_3^2 + 4 a_6`. -/
def b2 {R : Type*} [CommRing R] (a1 a2 : R) : R := a1 ^ 2 + 4 * a2
def b4 {R : Type*} [CommRing R] (a1 a3 a4 : R) : R := 2 * a4 + a1 * a3
def b6 {R : Type*} [CommRing R] (a3 a6 : R) : R := a3 ^ 2 + 4 * a6

/-- `c_4 = b_2^2 - 24 b_4`. -/
def c4 {R : Type*} [CommRing R] (a1 a2 a3 a4 : R) : R :=
  b2 a1 a2 ^ 2 - 24 * b4 a1 a3 a4

/-- `c_6 = -b_2^3 + 36 b_2 b_4 - 216 b_6`. -/
def c6 {R : Type*} [CommRing R] (a1 a2 a3 a4 a6 : R) : R :=
  -b2 a1 a2 ^ 3 + 36 * b2 a1 a2 * b4 a1 a3 a4 - 216 * b6 a3 a6

/-- `b_8 = a_1^2 a_6 + 4 a_2 a_6 - a_1 a_3 a_4 + a_2 a_3^2 - a_4^2`. -/
def b8 {R : Type*} [CommRing R] (a1 a2 a3 a4 a6 : R) : R :=
  a1 ^ 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ^ 2 - a4 ^ 2

/-- `Delta = -b_2^2 b_8 - 8 b_4^3 - 27 b_6^2 + 9 b_2 b_4 b_6`. -/
def Delta {R : Type*} [CommRing R] (a1 a2 a3 a4 a6 : R) : R :=
  -b2 a1 a2 ^ 2 * b8 a1 a2 a3 a4 a6 - 8 * b4 a1 a3 a4 ^ 3 -
    27 * b6 a3 a6 ^ 2 + 9 * b2 a1 a2 * b4 a1 a3 a4 * b6 a3 a6

/-- **`ECDLP.R392.H3`**:
1. general negation preserves the Weierstrass equation and is an involution;
2. it negates the universal short `Y` coordinate;
3. at `a1=a2=a3=0`, `c4 = -48 a4`, `c6 = -864 a6`, and
   `Delta = -16*(4 a4^3 + 27 a6^2)`. -/
theorem H3 {R : Type*} [CommRing R] :
    (∀ a1 a2 a3 a4 a6 x y : R, curveEq a1 a2 a3 a4 a6 x y →
      curveEq a1 a2 a3 a4 a6 x (negY a1 a3 x y) ∧
      negY a1 a3 x (negY a1 a3 x y) = y ∧
      shortY a1 a3 x (negY a1 a3 x y) = -shortY a1 a3 x y) ∧
    (∀ a4 a6 : R,
      c4 0 0 0 a4 = -48 * a4 ∧
      c6 0 0 0 a4 a6 = -864 * a6 ∧
      Delta 0 0 0 a4 a6 = -16 * (4 * a4 ^ 3 + 27 * a6 ^ 2)) := by
  constructor
  · intro a1 a2 a3 a4 a6 x y h
    unfold curveEq at h
    refine ⟨?_, ?_, ?_⟩
    · unfold curveEq negY
      have hnew : (-y - a1 * x - a3) ^ 2 +
          a1 * x * (-y - a1 * x - a3) + a3 * (-y - a1 * x - a3) =
          y ^ 2 + a1 * x * y + a3 * y := by ring
      rw [hnew]
      exact h
    · unfold negY; ring
    · unfold shortY negY; ring
  · intro a4 a6
    refine ⟨?_, ?_, ?_⟩
    · unfold c4 b2 b4; ring
    · unfold c6 b2 b4 b6; ring
    · unfold Delta b2 b4 b6 b8; ring

end ECDLP.R392
