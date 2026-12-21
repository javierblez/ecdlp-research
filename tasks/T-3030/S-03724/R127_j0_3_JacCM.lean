import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R127.3: Inversion-Free Jacobian CM Endomorphism Action on j = 0 Curves
Over any commutative ring `R` with cube root of unity `w^3 = 1`, if `(X, Y, Z)` lies on
`Y^2 = X^3 + b * Z^6`, then `(w * X, Y, Z)` also lies on `Y^2 = (w * X)^3 + b * Z^6`.
-/

theorem jacobian_j0_cm_endomorphism
    {R : Type*} [CommRing R] (b X Y Z w : R)
    (hw : w ^ 3 = 1) (hE : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    Y ^ 2 = (w * X) ^ 3 + b * Z ^ 6 := by
  calc Y ^ 2 = X ^ 3 + b * Z ^ 6 := hE
    _ = 1 * X ^ 3 + b * Z ^ 6 := by ring
    _ = w ^ 3 * X ^ 3 + b * Z ^ 6 := by rw [hw]
    _ = (w * X) ^ 3 + b * Z ^ 6 := by ring
