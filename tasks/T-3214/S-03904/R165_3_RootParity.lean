import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R165.3: Quadratic-Root Parity Uniqueness Identity
Over any commutative ring `R`, if `y1^2 = y2^2`, then `(y1 - y2) * (y1 + y2) = 0`.
-/

theorem sqrt_parity_diff_squares {R : Type*} [CommRing R] (y1 y2 : R)
    (hsq : y1 ^ 2 = y2 ^ 2) :
    (y1 - y2) * (y1 + y2) = 0 := by
  calc (y1 - y2) * (y1 + y2) = y1 ^ 2 - y2 ^ 2 := by ring
    _ = y2 ^ 2 - y2 ^ 2 := by rw [hsq]
    _ = 0 := by ring
