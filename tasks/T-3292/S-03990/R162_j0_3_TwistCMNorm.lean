import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R162_j0.3: Quadratic-Twist CM Norm Invariance
Over any commutative ring `R`, `(-t)^2 + 3 * v^2 = t^2 + 3 * v^2`.
-/

theorem j0_twist_cm_norm_inv {R : Type*} [CommRing R] (t v : R) :
    (-t) ^ 2 + 3 * v ^ 2 = t ^ 2 + 3 * v ^ 2 := by
  ring
