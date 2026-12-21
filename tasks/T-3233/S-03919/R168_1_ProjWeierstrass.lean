import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R168.1: Homogeneous Short-Weierstrass Projective Curve Embedding
Over any commutative ring `R`, if `y^2 = x^3 + a*x + b`, `X = x*Z`, and `Y = y*Z`,
then `Y^2 * Z = X^3 + a * X * Z^2 + b * Z^3`.
-/

theorem homogeneous_weierstrass_embed {R : Type*} [CommRing R] (a b x y X Y Z : R)
    (hcur : y ^ 2 = x ^ 3 + a * x + b) (hX : X = x * Z) (hY : Y = y * Z) :
    Y ^ 2 * Z = X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3 := by
  rw [hX, hY]
  calc (y * Z) ^ 2 * Z = y ^ 2 * Z ^ 3 := by ring
    _ = (x ^ 3 + a * x + b) * Z ^ 3 := by rw [hcur]
    _ = (x * Z) ^ 3 + a * (x * Z) * Z ^ 2 + b * Z ^ 3 := by ring
