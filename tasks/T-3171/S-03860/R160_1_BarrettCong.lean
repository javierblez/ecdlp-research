import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R160.1: Barrett Modular Reduction Residual Congruence
Over any commutative ring `R`, `(x - q * m) + q * m = x`.
-/

theorem barrett_residual_congruence {R : Type*} [CommRing R] (x q m : R) :
    (x - q * m) + q * m = x := by
  ring
