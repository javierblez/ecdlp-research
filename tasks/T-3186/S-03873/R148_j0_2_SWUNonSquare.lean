import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R148_j0.2: Simplified-SWU Quadratic-Character Flip Identity
Over any commutative ring `R`, if `t = Z * u^2`, then `t^3 = Z * (Z * u^3)^2`.
-/

theorem swu_nonsquare_cube_identity {R : Type*} [CommRing R] (t Z u : R)
    (ht : t = Z * u ^ 2) :
    t ^ 3 = Z * (Z * u ^ 3) ^ 2 := by
  rw [ht]
  ring
