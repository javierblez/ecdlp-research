import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R140_j0.3: BLS24 Exact D = -3 CM Discriminant Identity
Over any commutative ring `R`, if `3 * p = (u - 1)^2 * (u^8 - u^4 + 1) + 3 * u`,
then `12 * p - 3 * (u + 1)^2 = ((u - 1) * (2 * u^4 - 1))^2`.
-/

theorem bls24_cm_discriminant_3 {R : Type*} [CommRing R] (u p : R)
    (hp : 3 * p = (u - 1) ^ 2 * (u ^ 8 - u ^ 4 + 1) + 3 * u) :
    12 * p - 3 * (u + 1) ^ 2 = ((u - 1) * (2 * u ^ 4 - 1)) ^ 2 := by
  calc 12 * p - 3 * (u + 1) ^ 2 = 4 * (3 * p) - 3 * (u + 1) ^ 2 := by ring
    _ = 4 * ((u - 1) ^ 2 * (u ^ 8 - u ^ 4 + 1) + 3 * u) - 3 * (u + 1) ^ 2 := by rw [hp]
    _ = ((u - 1) * (2 * u ^ 4 - 1)) ^ 2 := by ring
