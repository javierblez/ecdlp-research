import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R161.1: Exact 2-Limb Karatsuba Multiplication Identity
Over any commutative ring `R`,
`(a0 + a1 * B) * (b0 + b1 * B) = a0 * b0 + ((a0 + a1) * (b0 + b1) - a0 * b0 - a1 * b1) * B + (a1 * b1) * B^2`.
-/

theorem karatsuba_two_limb_mul {R : Type*} [CommRing R] (a0 a1 b0 b1 B : R) :
    (a0 + a1 * B) * (b0 + b1 * B) =
    a0 * b0 + ((a0 + a1) * (b0 + b1) - a0 * b0 - a1 * b1) * B + (a1 * b1) * B ^ 2 := by
  ring
