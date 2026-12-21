import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R153.1: BLS12-381 Prime-Subgroup Order Divisibility
Over any commutative ring `R`, if `3 * p = (u - 1)^2 * (u^4 - u^2 + 1) + 3 * u`,
then `3 * (p + 1 - (u + 1)) = (u - 1)^2 * (u^4 - u^2 + 1)`.
-/

theorem bls12_order_divides_group {R : Type*} [CommRing R] (u p : R)
    (hp : 3 * p = (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) + 3 * u) :
    3 * (p + 1 - (u + 1)) = (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) := by
  calc 3 * (p + 1 - (u + 1)) = 3 * p - 3 * u := by ring
    _ = ((u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) + 3 * u) - 3 * u := by rw [hp]
    _ = (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) := by ring
