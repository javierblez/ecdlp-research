import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R154.3: MNT6 Pell-Equation CM Discriminant Identity
Over any commutative ring `R`, `3 * (4 * (4*x^2 + 1) - (1 - 2*x)^2) = (6*x + 1)^2 + 8`.
-/

theorem mnt6_cm_pell_equation {R : Type*} [CommRing R] (x : R) :
    3 * (4 * (4 * x ^ 2 + 1) - (1 - 2 * x) ^ 2) = (6 * x + 1) ^ 2 + 8 := by
  ring
