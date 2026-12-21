import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R160_j0.1: Semaev 3rd Summation Polynomial Full S_3 Symmetry on j=0 Curves
Over any commutative ring `R`, `f_3(x1, x2, x3)` is invariant under the transpositions
`(1 2)` and `(2 3)`, generating the full symmetric group `S_3`.
-/

def f3_j0 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3 +
  (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2))

theorem semaev_f3_j0_s3_symmetry {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    (f3_j0 b x1 x2 x3 = f3_j0 b x2 x1 x3) ∧
    (f3_j0 b x1 x2 x3 = f3_j0 b x1 x3 x2) := by
  unfold f3_j0
  constructor <;> ring
