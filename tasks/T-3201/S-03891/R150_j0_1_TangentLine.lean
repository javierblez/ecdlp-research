import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R150_j0.1: Sparse Miller-Loop Tangent Line Evaluation on j=0 Curves
Over any commutative ring `R`, if `yT^2 = xT^3 + b`, then
`2*yT*(yQ - yT) - 3*xT^2*(xQ - xT) = 2*yT*yQ - 3*xT^2*xQ + (xT^3 - 2*b)`.
-/

theorem ate_miller_sparse_tangent {R : Type*} [CommRing R] (b xT yT xQ yQ : R)
    (hT : yT ^ 2 = xT ^ 3 + b) :
    2 * yT * (yQ - yT) - 3 * xT ^ 2 * (xQ - xT) =
    2 * yT * yQ - 3 * xT ^ 2 * xQ + (xT ^ 3 - 2 * b) := by
  calc 2 * yT * (yQ - yT) - 3 * xT ^ 2 * (xQ - xT)
      = 2 * yT * yQ - 3 * xT ^ 2 * xQ + 3 * xT ^ 3 - 2 * yT ^ 2 := by ring
    _ = 2 * yT * yQ - 3 * xT ^ 2 * xQ + 3 * xT ^ 3 - 2 * (xT ^ 3 + b) := by rw [hT]
    _ = 2 * yT * yQ - 3 * xT ^ 2 * xQ + (xT ^ 3 - 2 * b) := by ring
