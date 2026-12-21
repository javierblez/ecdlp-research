import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R127.2: Projective Jacobian Scaling Equivalence on j = 0 Curves
Over any commutative ring `R`, if `Y^2 = X^3 + b * Z^6`, then for any scaling factor `lam`,
`(lam^2 * X, lam^3 * Y, lam * Z)` satisfies `(lam^3 * Y)^2 = (lam^2 * X)^3 + b * (lam * Z)^6`.
-/

theorem jacobian_j0_scaling_equiv
    {R : Type*} [CommRing R] (b X Y Z lam : R)
    (hE : Y ^ 2 = X ^ 3 + b * Z ^ 6) :
    (lam ^ 3 * Y) ^ 2 = (lam ^ 2 * X) ^ 3 + b * (lam * Z) ^ 6 := by
  calc (lam ^ 3 * Y) ^ 2 = lam ^ 6 * Y ^ 2 := by ring
    _ = lam ^ 6 * (X ^ 3 + b * Z ^ 6) := by rw [hE]
    _ = (lam ^ 2 * X) ^ 3 + b * (lam * Z) ^ 6 := by ring
