import Mathlib.Tactic.Ring

namespace R179_j0_1

def hessian (d X Y Z : ℤ) : ℤ := X ^ 3 + Y ^ 3 + Z ^ 3 - 3 * d * X * Y * Z

/-- The Hessian cubic X^3 + Y^3 + Z^3 - 3*d*X*Y*Z is invariant under the order-3
    cyclic coordinate permutation (X, Y, Z) -> (Y, Z, X), corresponding to translation
    by a 3-torsion point on the curve. -/
theorem hessian_cyclic_invariance (d X Y Z : ℤ) :
    hessian d X Y Z = hessian d Y Z X := by
  unfold hessian
  ring

end R179_j0_1
