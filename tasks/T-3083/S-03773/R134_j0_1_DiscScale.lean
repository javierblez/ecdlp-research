import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R134_j0.1: Weight-12 Modular Discriminant Sextic Scaling
Over any commutative ring `R`, scaling `b ↦ b * u^6` transforms the `j = 0`
discriminant `Delta = -432 * b^2` by `u^12`.
-/

theorem j0_discriminant_sextic_scaling {R : Type*} [CommRing R] (b u : R) :
    -432 * (b * u ^ 6) ^ 2 = u ^ 12 * (-432 * b ^ 2) := by
  ring
