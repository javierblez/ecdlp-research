import Mathlib.Tactic

/-!
# Exact Miller Chord/Vertical Line Divisor Algebra on Short Weierstrass Curves (D-02)

Original Lean 4 + Mathlib formalization of the cleared-denominator polynomial
identities driving Miller's algorithm for Weil and Tate pairings on
`E : y^2 = x^3 + a*x + b` over any `CommRing R`:

1. `chord_vanishes_at_P1_P2`: `chordLine x1 y1 x2 y2` vanishes identically at
   `(x1, y1)` and `(x2, y2)`.
2. `chord_vanishes_at_neg_sum`: given `P_3 = P_1 + P_2` satisfying the cleared-denominator
   slope relation `(x2 - x1) * (y3 + y1) = (y2 - y1) * (x1 - x3)`, the chord line
   vanishes identically at `-P_3 = (x3, -y3)`.
3. `vertical_vanishes_at_sum_and_neg`: `vertLine x3 x = x - x3` vanishes at `x = x3`,
   independently of `y`, so both `(x3, y3)` and `(x3, -y3)` are roots.
4. `chord_cubic_intersection_factor`: for any points `P_1, P_2` on `y^2 = x^3 + a*x + b`,
   the cleared-denominator intersection cubic
   `(x2 - x1)^2 * (x^3 + a*x + b) - ((y2 - y1)*(x - x1) + (x2 - x1)*y1)^2`
   factors identically as `(x2 - x1)^2 * (x - x1) * (x - x2) * (x - x3)` where
   `(x2 - x1)^2 * (x3 + x1 + x2) = (y2 - y1)^2`!
5. `tangent_vanishes_at_P_and_neg_double`: `tangentLine a x1 y1` vanishes at `(x1, y1)`
   and at `-2*P_1 = (x3, -y3)`.
6. `tangent_cubic_intersection_factor`: cleared-denominator tangent intersection cubic
   factors identically as `(2*y1)^2 * (x - x1)^2 * (x - x3)` where
   `(2*y1)^2 * (x3 + 2*x1) = (3*x1^2 + a)^2`!
-/

namespace MillerLineSlope

/-- Cleared-denominator chord line through `(x1, y1)` and `(x2, y2)`. -/
def chordLine {R : Type*} [CommRing R] (x1 y1 x2 y2 x y : R) : R :=
  (x2 - x1) * (y - y1) - (y2 - y1) * (x - x1)

/-- Vertical line through `(x3, ±y3)`. -/
def vertLine {R : Type*} [CommRing R] (x3 x : R) : R :=
  x - x3

/-- Cleared-denominator tangent line at `(x1, y1)` on `y^2 = x^3 + a*x + b`. -/
def tangentLine {R : Type*} [CommRing R] (a x1 y1 x y : R) : R :=
  (2 * y1) * (y - y1) - (3 * x1 ^ 2 + a) * (x - x1)

/-- **1. Chord line vanishes at `P_1` and `P_2`**. -/
theorem chord_vanishes_at_P1_P2 {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) :
    chordLine x1 y1 x2 y2 x1 y1 = 0 ∧ chordLine x1 y1 x2 y2 x2 y2 = 0 := by
  unfold chordLine
  constructor <;> ring

/-- **2. Chord line vanishes at `-P_3 = (x3, -y3)`**. -/
theorem chord_vanishes_at_neg_sum {R : Type*} [CommRing R]
    {x1 y1 x2 y2 x3 y3 : R}
    (hy3 : (x2 - x1) * (y3 + y1) = (y2 - y1) * (x1 - x3)) :
    chordLine x1 y1 x2 y2 x3 (-y3) = 0 := by
  unfold chordLine
  linear_combination -hy3

/-- **3. Vertical line vanishes at both `P_3` and `-P_3`**. -/
theorem vertical_vanishes_at_sum_and_neg {R : Type*} [CommRing R] (x3 : R) :
    vertLine x3 x3 = 0 := by
  unfold vertLine; ring

/-- **4. Cleared-denominator chord-curve intersection cubic factorization**. -/
theorem chord_cubic_intersection_factor {R : Type*} [CommRing R]
    {a b x1 y1 x2 y2 x3 x : R}
    (hc1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hc2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hx3 : (x2 - x1) ^ 2 * (x3 + x1 + x2) = (y2 - y1) ^ 2) :
    (x2 - x1) ^ 2 * (x ^ 3 + a * x + b) -
        ((y2 - y1) * (x - x1) + (x2 - x1) * y1) ^ 2 =
      (x2 - x1) ^ 2 * (x - x1) * (x - x2) * (x - x3) := by
  -- Use exact polynomial remainder identity from hc1, hc2, hx3
  have hlin : (y2 - y1) * ((x2 - x1) * (2 * y1)) =
      (x2 - x1) * ((y2 ^ 2 - y1 ^ 2) - (y2 - y1) ^ 2) := by ring
  have hdiff : y2 ^ 2 - y1 ^ 2 = (x2 - x1) * (x2 ^ 2 + x1 * x2 + x1 ^ 2 + a) := by
    linear_combination hc2 - hc1
  linear_combination
    (x - x1) * (x - x2) * hx3 -
    (x - x1) * hlin -
    (x - x1) * (x2 - x1) * hdiff -
    (x2 - x1) ^ 2 * hc1

/-- **5. Tangent line vanishes at `P_1` and at `-2*P_1 = (x3, -y3)`**. -/
theorem tangent_vanishes_at_P_and_neg_double {R : Type*} [CommRing R]
    {a x1 y1 x3 y3 : R}
    (hy3 : (2 * y1) * (y3 + y1) = (3 * x1 ^ 2 + a) * (x1 - x3)) :
    tangentLine a x1 y1 x1 y1 = 0 ∧ tangentLine a x1 y1 x3 (-y3) = 0 := by
  unfold tangentLine
  constructor
  · ring
  · linear_combination -hy3

/-- **6. Cleared-denominator tangent-curve intersection cubic factorization**. -/
theorem tangent_cubic_intersection_factor {R : Type*} [CommRing R]
    {a b x1 y1 x3 x : R}
    (hc1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hx3 : (2 * y1) ^ 2 * (x3 + 2 * x1) = (3 * x1 ^ 2 + a) ^ 2) :
    (2 * y1) ^ 2 * (x ^ 3 + a * x + b) -
        ((3 * x1 ^ 2 + a) * (x - x1) + (2 * y1) * y1) ^ 2 =
      (2 * y1) ^ 2 * (x - x1) ^ 2 * (x - x3) := by
  linear_combination
    (x - x1) ^ 2 * hx3 - (2 * y1) ^ 2 * hc1

end MillerLineSlope
