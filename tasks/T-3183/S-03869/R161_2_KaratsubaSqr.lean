import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R161.2: Exact 2-Limb Karatsuba Squaring Identity
Over any commutative ring `R`,
`(a0 + a1 * B)^2 = a0^2 + ((a0 + a1)^2 - a0^2 - a1^2) * B + a1^2 * B^2`.
-/

theorem karatsuba_two_limb_sqr {R : Type*} [CommRing R] (a0 a1 B : R) :
    (a0 + a1 * B) ^ 2 =
    a0 ^ 2 + ((a0 + a1) ^ 2 - a0 ^ 2 - a1 ^ 2) * B + a1 ^ 2 * B ^ 2 := by
  ring
