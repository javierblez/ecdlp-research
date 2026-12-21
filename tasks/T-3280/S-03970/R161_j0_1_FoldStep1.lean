import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R161_j0.1: Pseudo-Mersenne Solinas 1-Fold Congruence
Over any commutative ring `R`, if `B = p + c`, then
`(x_lo + B * x_hi) - (x_lo + c * x_hi) = p * x_hi`.
-/

theorem solinas_fold_step1 {R : Type*} [CommRing R] (B p c x_lo x_hi : R)
    (hB : B = p + c) :
    (x_lo + B * x_hi) - (x_lo + c * x_hi) = p * x_hi := by
  rw [hB]
  ring
