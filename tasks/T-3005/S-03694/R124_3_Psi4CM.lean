import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R124.3: Strict mu_3 CM Invariance of the 4-Torsion Division Polynomial Factor f_4 on j = 0 Curves
Over any commutative ring `R` with cube root of unity `w^3 = 1`, the x-factor of psi_4 on `y^2 = x^3 + b`,
namely `f_4(x) = x^6 + 20 * b * x^3 - 8 * b^2`, is strictly invariant under `x |-> w * x`.
-/

theorem j0_divpoly_psi4_cm_invariant
    {R : Type*} [CommRing R] (b x w : R) (hw : w ^ 3 = 1) :
    (w * x) ^ 6 + 20 * b * (w * x) ^ 3 - 8 * b ^ 2 = x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 := by
  have h3 : (w * x) ^ 3 = x ^ 3 := by
    calc (w * x) ^ 3 = w ^ 3 * x ^ 3 := by ring
      _ = 1 * x ^ 3 := by rw [hw]
      _ = x ^ 3 := by ring
  have h6 : (w * x) ^ 6 = x ^ 6 := by
    calc (w * x) ^ 6 = ((w * x) ^ 3) ^ 2 := by ring
      _ = (x ^ 3) ^ 2 := by rw [h3]
      _ = x ^ 6 := by ring
  rw [h3, h6]
