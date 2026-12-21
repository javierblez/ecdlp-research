import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R138_j0.2: Eisenstein-to-Loeschian 4x Equivalence
Over any commutative ring `R`, `4 * (u^2 - u*v + v^2) = (2*u - v)^2 + 3*v^2`.
-/

theorem eisenstein_to_loeschian_4x {R : Type*} [CommRing R] (u v : R) :
    4 * (u ^ 2 - u * v + v ^ 2) = (2 * u - v) ^ 2 + 3 * v ^ 2 := by
  ring
