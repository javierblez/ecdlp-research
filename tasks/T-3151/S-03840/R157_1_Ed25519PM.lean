import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R157.1: Ed25519 / Curve25519 2^255 - 19 Pseudo-Mersenne Folding
Over any commutative ring `R`, if `p = R_base - 19`, then
`(hi * R_base + lo) - (19 * hi + lo) = hi * p`.
-/

theorem ed25519_pm_fold {R : Type*} [CommRing R] (R_base p hi lo : R)
    (hp : p = R_base - 19) :
    (hi * R_base + lo) - (19 * hi + lo) = hi * p := by
  rw [hp]
  ring
