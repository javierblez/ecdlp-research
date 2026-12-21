import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R158_j0.1: Supersingular j=0 Cube-Root Bijection for p = 3*k + 2
Over any commutative ring `R`, if `x^(3*k + 1) = 1`, then `(x^(2*k + 1))^3 = x`.
-/

theorem supersingular_j0_cube_bijection {R : Type*} [CommRing R] (x : R) (k : ℕ)
    (hflt : x ^ (3 * k + 1) = 1) :
    (x ^ (2 * k + 1)) ^ 3 = x := by
  calc (x ^ (2 * k + 1)) ^ 3 = x ^ ((2 * k + 1) * 3) := (pow_mul x (2 * k + 1) 3).symm
    _ = x ^ (2 * (3 * k + 1) + 1) := by congr 1; omega
    _ = x ^ (2 * (3 * k + 1)) * x := pow_succ x (2 * (3 * k + 1))
    _ = (x ^ (3 * k + 1)) ^ 2 * x := by rw [mul_comm 2 (3 * k + 1), pow_mul]
    _ = 1 ^ 2 * x := by rw [hflt]
    _ = x := by ring
