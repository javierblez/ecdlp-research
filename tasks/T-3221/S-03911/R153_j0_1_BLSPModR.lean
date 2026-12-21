import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R153_j0.1: BLS12 G2 Frobenius Eigenvalue Congruence 3*(p - u) = (u - 1)^2 * r
Over any commutative ring `R`, if `3 * p = (u - 1)^2 * r + 3 * u`, then
`3 * (p - u) = (u - 1)^2 * r`.
-/

theorem bls12_g2_frob_eigenvalue {R : Type*} [CommRing R] (p r u : R)
    (hp : 3 * p = (u - 1) ^ 2 * r + 3 * u) :
    3 * (p - u) = (u - 1) ^ 2 * r := by
  calc 3 * (p - u) = 3 * p - 3 * u := by ring
    _ = ((u - 1) ^ 2 * r + 3 * u) - 3 * u := by rw [hp]
    _ = (u - 1) ^ 2 * r := by ring
