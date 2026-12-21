import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R119.1: Total S_3 Symmetry of Semaev's 3rd Summation Polynomial on j = 0 Curves
Over any commutative ring `R`, `semaevF3 b x1 x2 x3` is invariant under the S_3 generators
`(x1, x2)` and `(x2, x3)`.
-/

def semaevF3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * ((x1 + x2) * (x1 * x2) + 2 * b) * x3 +
    ((x1 * x2) ^ 2 - 4 * b * (x1 + x2))

theorem semaev_f3_symmetric
    {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    semaevF3 b x1 x2 x3 = semaevF3 b x2 x1 x3 ∧
    semaevF3 b x1 x2 x3 = semaevF3 b x1 x3 x2 := by
  constructor <;> unfold semaevF3 <;> ring
