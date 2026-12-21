import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R141_j0.2: Pasta 2-Cycle CM Norm-Difference Coupling
Over any commutative ring `R`, if `4*p = tP^2 + 3*cP^2`, `4*q = tV^2 + 3*cV^2`,
and `tP + tV = 2`, then `4*(p - q) = 4*(tP - 1) + 3*(cP^2 - cV^2)`.
-/

theorem pasta_2cycle_cm_diff {R : Type*} [CommRing R] (p q tP tV cP cV : R)
    (hcmP : 4 * p = tP ^ 2 + 3 * cP ^ 2)
    (hcmV : 4 * q = tV ^ 2 + 3 * cV ^ 2)
    (hsum : tP + tV = 2) :
    4 * (p - q) = 4 * (tP - 1) + 3 * (cP ^ 2 - cV ^ 2) := by
  have htV : tV = 2 - tP := by
    calc tV = (tP + tV) - tP := by ring
      _ = 2 - tP := by rw [hsum]
  calc 4 * (p - q) = 4 * p - 4 * q := by ring
    _ = (tP ^ 2 + 3 * cP ^ 2) - (tV ^ 2 + 3 * cV ^ 2) := by rw [hcmP, hcmV]
    _ = (tP ^ 2 + 3 * cP ^ 2) - ((2 - tP) ^ 2 + 3 * cV ^ 2) := by rw [htV]
    _ = 4 * (tP - 1) + 3 * (cP ^ 2 - cV ^ 2) := by ring
