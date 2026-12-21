import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R161_j0.2: Pseudo-Mersenne Solinas 2-Fold Complete Congruence
Over any commutative ring `R`, if `B = p + c` and `y_lo + B * y_hi = x_lo + c * x_hi`,
then `(x_lo + B * x_hi) - (y_lo + c * y_hi) = p * (x_hi + y_hi)`.
-/

theorem solinas_fold_step2 {R : Type*} [CommRing R] (B p c x_lo x_hi y_lo y_hi : R)
    (hB : B = p + c) (hy : y_lo + B * y_hi = x_lo + c * x_hi) :
    (x_lo + B * x_hi) - (y_lo + c * y_hi) = p * (x_hi + y_hi) := by
  calc (x_lo + B * x_hi) - (y_lo + c * y_hi)
      = (x_lo + c * x_hi) + (B - c) * x_hi - (y_lo + c * y_hi) := by ring
    _ = (y_lo + B * y_hi) + (B - c) * x_hi - (y_lo + c * y_hi) := by rw [← hy]
    _ = (B - c) * (x_hi + y_hi) := by ring
    _ = (p + c - c) * (x_hi + y_hi) := by rw [hB]
    _ = p * (x_hi + y_hi) := by ring
