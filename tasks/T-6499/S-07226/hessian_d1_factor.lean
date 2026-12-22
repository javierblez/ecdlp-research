import Mathlib.Tactic

/-!
The singular Hessian cubic for d = 1 factors as a linear form times a quadratic form.
-/

/-- `X^3 + Y^3 + Z^3 - 3 X Y Z = (X + Y + Z) (X^2 + Y^2 + Z^2 - X Y - Y Z - Z X)`. -/
theorem hessian_d1_factor {R : Type*} [CommRing R] (X Y Z : R) :
    X ^ 3 + Y ^ 3 + Z ^ 3 - 3 * X * Y * Z =
      (X + Y + Z) * (X ^ 2 + Y ^ 2 + Z ^ 2 - X * Y - Y * Z - Z * X) := by
  ring
