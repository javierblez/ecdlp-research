import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R153_j0.2: BLS12 Curve Order & Cofactor Identity 3*(p + 1 - t) = (u - 1)^2 * r
Over any commutative ring `R`, if `t = u + 1` and `3 * p = (u - 1)^2 * r + 3 * u`,
then `3 * (p + 1 - t) = (u - 1)^2 * r`.
-/

theorem bls12_curve_order_cofactor {R : Type*} [CommRing R] (p r t u : R)
    (ht : t = u + 1) (hp : 3 * p = (u - 1) ^ 2 * r + 3 * u) :
    3 * (p + 1 - t) = (u - 1) ^ 2 * r := by
  calc 3 * (p + 1 - t) = 3 * p + 3 - 3 * t := by ring
    _ = ((u - 1) ^ 2 * r + 3 * u) + 3 - 3 * (u + 1) := by rw [hp, ht]
    _ = (u - 1) ^ 2 * r := by ring
