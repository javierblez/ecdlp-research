import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R140_j0.1: BLS24 Prime-Subgroup Order Divisibility
Over any commutative ring `R`, if `3 * p = (u - 1)^2 * (u^8 - u^4 + 1) + 3 * u`,
then `3 * (p + 1 - (u + 1)) = (u - 1)^2 * (u^8 - u^4 + 1)`.
-/

theorem bls24_order_divides_group {R : Type*} [CommRing R] (u p : R)
    (hp : 3 * p = (u - 1) ^ 2 * (u ^ 8 - u ^ 4 + 1) + 3 * u) :
    3 * (p + 1 - (u + 1)) = (u - 1) ^ 2 * (u ^ 8 - u ^ 4 + 1) := by
  calc 3 * (p + 1 - (u + 1)) = 3 * p - 3 * u := by ring
    _ = ((u - 1) ^ 2 * (u ^ 8 - u ^ 4 + 1) + 3 * u) - 3 * u := by rw [hp]
    _ = (u - 1) ^ 2 * (u ^ 8 - u ^ 4 + 1) := by ring
