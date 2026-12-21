import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R124.2: mu_3 CM Equivariance of the 3-Torsion Division Polynomial psi_3 on j = 0 Curves
Over any commutative ring `R` with cube root of unity `w^3 = 1`,
`psi_3(w * x) = 3 * (w * x)^4 + 12 * b * (w * x) = w * (3 * x^4 + 12 * b * x)`.
-/

theorem j0_divpoly_psi3_cm_equivariant
    {R : Type*} [CommRing R] (b x w : R) (hw : w ^ 3 = 1) :
    3 * (w * x) ^ 4 + 12 * b * (w * x) = w * (3 * x ^ 4 + 12 * b * x) := by
  have h4 : w ^ 4 = w := by
    calc w ^ 4 = w ^ 3 * w := by ring
      _ = 1 * w := by rw [hw]
      _ = w := by ring
  calc 3 * (w * x) ^ 4 + 12 * b * (w * x)
      = w ^ 4 * (3 * x ^ 4) + w * (12 * b * x) := by ring
    _ = w * (3 * x ^ 4) + w * (12 * b * x) := by rw [h4]
    _ = w * (3 * x ^ 4 + 12 * b * x) := by ring
