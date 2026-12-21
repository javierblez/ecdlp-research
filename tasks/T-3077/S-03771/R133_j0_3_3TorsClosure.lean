import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R133_j0.3: mu_3 Closure on j=0 3-Torsion Roots x^3 + 4*b = 0
Over any commutative ring `R`, if `x^3 + 4*b = 0` and `w^3 = 1`, then
`(w * x)^3 + 4*b = 0`, showing `mu_3` permutes the 3-torsion x-coordinates.
-/

theorem j0_3torsion_mu3_orbit {R : Type*} [CommRing R] (b x w : R)
    (hpsi : x ^ 3 + 4 * b = 0) (hw : w ^ 3 = 1) :
    (w * x) ^ 3 + 4 * b = 0 := by
  calc (w * x) ^ 3 + 4 * b = w ^ 3 * x ^ 3 + 4 * b := by ring
    _ = 1 * x ^ 3 + 4 * b := by rw [hw]
    _ = x ^ 3 + 4 * b := by ring
    _ = 0 := hpsi
