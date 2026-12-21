import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R133_j0.2: psi_3 Cube-Branch Doubling-to-Negation Identity (2*P = -P)
For any point `(x, y)` on `y^2 = x^3 + b` satisfying `x^3 + 4*b = 0`, the
doubling numerator satisfies `9*x^4 - 8*x*y^2 = 4*y^2*x`, hence `x_{2P} = x`
and `3*P = O`.
-/

theorem j0_psi3_cube_branch {R : Type*} [CommRing R] (b x y : R)
    (hpsi : x ^ 3 + 4 * b = 0) (hcur : y ^ 2 = x ^ 3 + b) :
    9 * x ^ 4 - 8 * x * y ^ 2 = 4 * y ^ 2 * x := by
  calc 9 * x ^ 4 - 8 * x * y ^ 2
      = 9 * x * x ^ 3 - 8 * x * (x ^ 3 + b) := by rw [hcur]; ring
    _ = 4 * (x ^ 3 + b) * x - 3 * x * (x ^ 3 + 4 * b) := by ring
    _ = 4 * y ^ 2 * x - 3 * x * 0 := by rw [hcur, hpsi]
    _ = 4 * y ^ 2 * x := by ring
