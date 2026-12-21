import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R147_j0.2: Dual 3-Isogeny Scaling Isomorphism E_{729b} ≅ E_b
Over any commutative ring `R`, if `y^2 = x^3 + b`, then
`(27 * y)^2 = (9 * x)^3 + 729 * b`.
-/

theorem dual_3isogeny_scaling_iso {R : Type*} [CommRing R] (b x y : R)
    (hcur : y ^ 2 = x ^ 3 + b) :
    (27 * y) ^ 2 = (9 * x) ^ 3 + 729 * b := by
  calc (27 * y) ^ 2 = 729 * y ^ 2 := by ring
    _ = 729 * (x ^ 3 + b) := by rw [hcur]
    _ = (9 * x) ^ 3 + 729 * b := by ring
