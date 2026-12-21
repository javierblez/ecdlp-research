import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R148_j0.3: Cleared-Denominator Simplified-SWU Cancellation Identity
Over any commutative ring `R`,
`A * (-B * (t^2 + t + 1)) * t * (t + 1) + B * (A * (t^2 + t)) * (t^2 + t + 1) = 0`.
-/

theorem swu_cleared_denom_cancel {R : Type*} [CommRing R] (A B t : R) :
    A * (-B * (t ^ 2 + t + 1)) * t * (t + 1) +
    B * (A * (t ^ 2 + t)) * (t ^ 2 + t + 1) = 0 := by
  ring
