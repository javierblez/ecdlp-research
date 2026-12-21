import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R160_j0.3: Semaev f_3 Diagonal Doubling Specialization on j=0 Curves
Over any commutative ring `R`,
`f_3(x, x, x3) = -4 * (x^3 + b) * x3 + (x^4 - 8 * b * x)`.
-/

def f3_j0 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3 +
  (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2))

theorem semaev_f3_j0_diag_doubling {R : Type*} [CommRing R] (b x x3 : R) :
    f3_j0 b x x x3 = -4 * (x ^ 3 + b) * x3 + (x ^ 4 - 8 * b * x) := by
  unfold f3_j0
  ring
