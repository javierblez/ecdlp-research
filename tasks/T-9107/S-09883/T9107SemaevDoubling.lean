import Mathlib.Tactic

/-!
# T-9107 (`ECDLP.R388.H3`): Semaev `f_3` doubling degeneration and
3-torsion diagonal

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.
-/

namespace ECDLP.R388

/-- General Semaev third summation polynomial for `y^2 = x^3 + a*x + b`. -/
def f3 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 -
    2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3 +
    (x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2)

/-- **`ECDLP.R388.H3`**:
1. diagonal doubling degeneration
   `f3(x,x,x3) = -4(x^3+a*x+b)*x3 + ((x^2-a)^2 - 8*b*x)`;
2. 3-torsion diagonal `f3(x,x,x) = -(3x^4+6a x^2+12b x - a^2)`. -/
theorem H3 {R : Type*} [CommRing R] :
    (∀ (a b x x3 : R),
      f3 a b x x x3 =
        -4 * (x ^ 3 + a * x + b) * x3 +
          ((x ^ 2 - a) ^ 2 - 8 * b * x)) ∧
    (∀ (a b x : R),
      f3 a b x x x =
        -(3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2)) := by
  constructor
  · intro a b x x3
    unfold f3
    ring
  · intro a b x
    unfold f3
    ring

end ECDLP.R388
