import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R165.2: Prime-Field Modular Square Root for p = 5 mod 8 (Curve25519 Branch)
Over any commutative ring `R`, if `i^2 = -1` and `a^(2*k + 1) = -1`, then
`(i * a^(k + 1))^2 = a`.
-/

theorem sqrt_p5mod8_correct {R : Type*} [CommRing R] (a i : R) (k : ℕ)
    (hi : i ^ 2 = -1) (hneg : a ^ (2 * k + 1) = -1) :
    (i * a ^ (k + 1)) ^ 2 = a := by
  calc (i * a ^ (k + 1)) ^ 2 = i ^ 2 * (a ^ (k + 1)) ^ 2 := by ring
    _ = (-1) * a ^ ((k + 1) * 2) := by rw [hi, ← pow_mul]
    _ = (-1) * a ^ (2 * k + 1 + 1) := by congr 2; omega
    _ = (-1) * (a ^ (2 * k + 1) * a) := by rw [pow_succ]
    _ = (-1) * ((-1) * a) := by rw [hneg]
    _ = a := by ring
