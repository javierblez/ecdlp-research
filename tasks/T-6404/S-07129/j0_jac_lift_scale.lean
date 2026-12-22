import Mathlib.Tactic

/-!
Jacobian common-denominator lift on a j = 0 curve.
A point satisfying Y^2 = X^3 + b Z1^6 stays on the scaled equation
after U = X Z2^2 and S = Y Z2^3.
-/

/-- Scaling a Jacobian point by `Z2` preserves the `j = 0` curve equation. -/
theorem j0_jac_lift_scale {R : Type*} [CommRing R]
    (X Y Z1 Z2 b U S : R)
    (hcurve : Y ^ 2 = X ^ 3 + b * Z1 ^ 6)
    (hU : U = X * Z2 ^ 2)
    (hS : S = Y * Z2 ^ 3) :
    S ^ 2 = U ^ 3 + b * (Z1 * Z2) ^ 6 := by
  rw [hS, hU]
  calc
    (Y * Z2 ^ 3) ^ 2 = Y ^ 2 * Z2 ^ 6 := by ring
    _ = (X ^ 3 + b * Z1 ^ 6) * Z2 ^ 6 := by rw [hcurve]
    _ = (X * Z2 ^ 2) ^ 3 + b * (Z1 * Z2) ^ 6 := by ring
