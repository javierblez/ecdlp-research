import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R147_j0.3: 3-Isogeny Discriminant Scaling on j=0 Curves
Over any commutative ring `R`, `(-27 * b)^2 = 729 * b^2`.
-/

theorem velu_3isogeny_disc_scale {R : Type*} [CommRing R] (b : R) :
    (-27 * b) ^ 2 = 729 * b ^ 2 := by
  ring
