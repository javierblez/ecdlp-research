import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R153_j0.3: BLS12 Exact CM Discriminant Identity 3*(4*p - t^2) = ((u-1)*(2*u^2-1))^2
Over any commutative ring `R`, if `r = u^4 - u^2 + 1`, `t = u + 1`, and
`3 * p = (u - 1)^2 * r + 3 * u`, then `3 * (4 * p - t^2) = ((u - 1) * (2 * u^2 - 1))^2`.
-/

theorem bls12_cm_discriminant {R : Type*} [CommRing R] (p r t u : R)
    (hr : r = u ^ 4 - u ^ 2 + 1) (ht : t = u + 1)
    (hp : 3 * p = (u - 1) ^ 2 * r + 3 * u) :
    3 * (4 * p - t ^ 2) = ((u - 1) * (2 * u ^ 2 - 1)) ^ 2 := by
  calc 3 * (4 * p - t ^ 2) = 4 * (3 * p) - 3 * t ^ 2 := by ring
    _ = 4 * ((u - 1) ^ 2 * r + 3 * u) - 3 * (u + 1) ^ 2 := by rw [hp, ht]
    _ = 4 * ((u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) + 3 * u) - 3 * (u + 1) ^ 2 := by rw [hr]
    _ = ((u - 1) * (2 * u ^ 2 - 1)) ^ 2 := by ring
