import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R127.1: Inversion-Free Jacobian Point Doubling Closure on j = 0 Curves
Over any commutative ring `R`, if `(X, Y, Z)` lies on `Y^2 = X^3 + b * Z^6`, then the
inversion-free Jacobian doubling formula `M = 3*X^2`, `S = 4*X*Y^2`,
`X3 = M^2 - 2*S`, `Y3 = M*(S - X3) - 8*Y^4`, `Z3 = 2*Y*Z` satisfies `Y3^2 = X3^3 + b * Z3^6`.
-/

theorem jacobian_j0_doubling_on_curve
    {R : Type*} [CommRing R] (b X Y Z : R)
    (hE : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    (3 * X ^ 2 * (4 * X * Y ^ 2 - ((3 * X ^ 2) ^ 2 - 2 * (4 * X * Y ^ 2))) - 8 * Y ^ 4) ^ 2 =
      ((3 * X ^ 2) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 + b * (2 * Y * Z) ^ 6 := by
  have hbZ : b * Z ^ 6 = Y ^ 2 - X ^ 3 := by
    calc b * Z ^ 6 = (X ^ 3 + b * Z ^ 6) - X ^ 3 := by ring
      _ = Y ^ 2 - X ^ 3 := by rw [← hE]
  calc (3 * X ^ 2 * (4 * X * Y ^ 2 - ((3 * X ^ 2) ^ 2 - 2 * (4 * X * Y ^ 2))) - 8 * Y ^ 4) ^ 2
      = ((3 * X ^ 2) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 + 64 * Y ^ 6 * (Y ^ 2 - X ^ 3) := by ring
    _ = ((3 * X ^ 2) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 + 64 * Y ^ 6 * (b * Z ^ 6) := by rw [← hbZ]
    _ = ((3 * X ^ 2) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 + b * (2 * Y * Z) ^ 6 := by ring
