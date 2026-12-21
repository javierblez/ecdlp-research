import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R142_j0.1: Exact secp256k1 Pseudo-Mersenne Modular Folding
Over any commutative ring `R`, if `p = R_base - c`, then
`(hi * R_base + lo) - (hi * c + lo) = hi * p`.
-/

theorem secp256k1_pm_fold {R : Type*} [CommRing R] (R_base c p hi lo : R)
    (hp : p = R_base - c) :
    (hi * R_base + lo) - (hi * c + lo) = hi * p := by
  rw [hp]
  ring
