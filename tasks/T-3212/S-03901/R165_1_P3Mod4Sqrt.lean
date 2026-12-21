import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R165.1: Prime-Field Modular Square Root for p = 3 mod 4 (secp256k1 / BLS12-381)
Over any commutative ring `R`, if `a^(2*k + 1) = 1`, then `(a^(k + 1))^2 = a`.
-/

theorem sqrt_p3mod4_correct {R : Type*} [CommRing R] (a : R) (k : ℕ)
    (hqr : a ^ (2 * k + 1) = 1) :
    (a ^ (k + 1)) ^ 2 = a := by
  calc (a ^ (k + 1)) ^ 2 = a ^ ((k + 1) * 2) := (pow_mul a (k + 1) 2).symm
    _ = a ^ (2 * k + 1 + 1) := by congr 1; omega
    _ = a ^ (2 * k + 1) * a := pow_succ a (2 * k + 1)
    _ = 1 * a := by rw [hqr]
    _ = a := one_mul a
