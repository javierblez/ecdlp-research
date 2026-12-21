import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R148_j0.1: Simplified-SWU Cubic Ratio Identity g(t*X1) = t^3 * g(X1)
Over any commutative ring `R`, if `A*X1*t*(t + 1) + B*(t^2 + t + 1) = 0`, then
`(t*X1)^3 + A*(t*X1) + B = t^3 * (X1^3 + A*X1 + B)`.
-/

theorem swu_cubic_ratio_identity {R : Type*} [CommRing R] (A B X1 t : R)
    (hswu : A * X1 * t * (t + 1) + B * (t ^ 2 + t + 1) = 0) :
    (t * X1) ^ 3 + A * (t * X1) + B = t ^ 3 * (X1 ^ 3 + A * X1 + B) := by
  have hdiff : ((t * X1) ^ 3 + A * (t * X1) + B) - t ^ 3 * (X1 ^ 3 + A * X1 + B) =
      -(t - 1) * (A * X1 * t * (t + 1) + B * (t ^ 2 + t + 1)) := by ring
  rw [hswu, mul_zero] at hdiff
  exact sub_eq_zero.mp hdiff
