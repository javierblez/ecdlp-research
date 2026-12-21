import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R131_j0.3: Cubic-Twist Eisenstein Norm Identity
Over any commutative ring `R`, if `4 * p = t^2 + 3 * c^2`, then the cubic-twist
trace/co-trace pair satisfies `16 * p = (-t + 3 * c)^2 + 3 * (t + c)^2`.
-/

theorem j0_cubic_twist_eisenstein_norm {R : Type*} [CommRing R] (p t c : R)
    (h : 4 * p = t ^ 2 + 3 * c ^ 2) :
    16 * p = (-t + 3 * c) ^ 2 + 3 * (t + c) ^ 2 := by
  calc 16 * p = 4 * (4 * p) := by ring
    _ = 4 * (t ^ 2 + 3 * c ^ 2) := by rw [h]
    _ = (-t + 3 * c) ^ 2 + 3 * (t + c) ^ 2 := by ring
