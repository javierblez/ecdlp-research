import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R155_j0.3: Cubic-Twist CM Norm Conservation Identity
Over any commutative ring `R`,
`(t + 3 * v)^2 + 3 * (t - v)^2 = 4 * (t^2 + 3 * v^2)`.
-/

theorem cubic_twist_cm_norm_cons {R : Type*} [CommRing R] (t v : R) :
    (t + 3 * v) ^ 2 + 3 * (t - v) ^ 2 = 4 * (t ^ 2 + 3 * v ^ 2) := by
  ring
