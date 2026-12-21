import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R146_j0.2: Exact Velu 2-Isogeny Curve-Membership Identity
Over any commutative ring `R`, if `y^2 = x^3 + A*x^2 + B*x`, then the Vélu
2-isogeny `X = (x^2 + B)/x, Y = y*(x^2 - B)/x^2` maps `E` onto
`Y^2 = X^3 + A*X^2 - 4*B*X - 4*A*B` in exact cleared-denominator form.
-/

theorem velu_2isogeny_curve_eq {R : Type*} [CommRing R] (A B x y : R)
    (hcur : y ^ 2 = x ^ 3 + A * x ^ 2 + B * x) :
    x * ((x ^ 2 + B) ^ 3 + A * x * (x ^ 2 + B) ^ 2 -
      4 * B * x ^ 2 * (x ^ 2 + B) - 4 * A * B * x ^ 3) =
    y ^ 2 * (x ^ 2 - B) ^ 2 := by
  calc x * ((x ^ 2 + B) ^ 3 + A * x * (x ^ 2 + B) ^ 2 -
        4 * B * x ^ 2 * (x ^ 2 + B) - 4 * A * B * x ^ 3)
      = (x ^ 3 + A * x ^ 2 + B * x) * (x ^ 2 - B) ^ 2 := by ring
    _ = y ^ 2 * (x ^ 2 - B) ^ 2 := by rw [hcur]
