import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R160_j0.2: Semaev 3rd Summation Polynomial CM Equivariance on j=0 Curves
Over any commutative ring `R`, if `ω^3 = 1`, then
`f_3(ω*x1, ω*x2, ω*x3) = ω * f_3(x1, x2, x3)`.
-/

def f3_j0 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3 +
  (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2))

theorem semaev_f3_j0_cm_equivariance {R : Type*} [CommRing R] (b x1 x2 x3 ω : R)
    (hω : ω ^ 3 = 1) :
    f3_j0 b (ω * x1) (ω * x2) (ω * x3) = ω * f3_j0 b x1 x2 x3 := by
  unfold f3_j0
  calc (ω * x1 - ω * x2) ^ 2 * (ω * x3) ^ 2 -
        2 * (ω * x1 * (ω * x2) * (ω * x1 + ω * x2) + 2 * b) * (ω * x3) +
        ((ω * x1) ^ 2 * (ω * x2) ^ 2 - 4 * b * (ω * x1 + ω * x2))
      = ω ^ 3 * (ω * ((x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 * x2 * (x1 + x2)) * x3 + x1 ^ 2 * x2 ^ 2)) -
        ω * (4 * b * x3 + 4 * b * (x1 + x2)) := by ring
    _ = 1 * (ω * ((x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 * x2 * (x1 + x2)) * x3 + x1 ^ 2 * x2 ^ 2)) -
        ω * (4 * b * x3 + 4 * b * (x1 + x2)) := by rw [hω]
    _ = ω * ((x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3 +
        (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2))) := by ring
