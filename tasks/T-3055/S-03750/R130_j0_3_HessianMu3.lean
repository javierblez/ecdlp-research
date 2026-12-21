import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R130_j0.3: Hessian mu_3 3-Torsion Translation Invariance
For any cube root of unity `w` (`w^3 = 1`) in a commutative ring `R`,
`(X, w*Y, w^2*Z)` lies on the Hessian curve `X^3 + Y^3 + Z^3 = 3*D*X*Y*Z`
whenever `(X, Y, Z)` does.
-/

theorem hessian_mu3_invariance {R : Type*} [CommRing R] (D X Y Z w : R)
    (hw : w ^ 3 = 1)
    (hcur : X ^ 3 + Y ^ 3 + Z ^ 3 = 3 * D * X * Y * Z) :
    X ^ 3 + (w * Y) ^ 3 + (w ^ 2 * Z) ^ 3 = 3 * D * X * (w * Y) * (w ^ 2 * Z) := by
  calc X ^ 3 + (w * Y) ^ 3 + (w ^ 2 * Z) ^ 3
      = X ^ 3 + w ^ 3 * Y ^ 3 + (w ^ 3) ^ 2 * Z ^ 3 := by ring
    _ = X ^ 3 + 1 * Y ^ 3 + 1 ^ 2 * Z ^ 3 := by rw [hw]
    _ = X ^ 3 + Y ^ 3 + Z ^ 3 := by ring
    _ = 3 * D * X * Y * Z := hcur
    _ = 3 * D * X * Y * Z * 1 := by ring
    _ = 3 * D * X * Y * Z * w ^ 3 := by rw [hw]
    _ = 3 * D * X * (w * Y) * (w ^ 2 * Z) := by ring
