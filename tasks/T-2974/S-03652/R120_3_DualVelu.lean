import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R120.3: Dual 3-Isogeny Scaling & Pullback Back to E(y^2 = x^3 + b)
Over any commutative ring `R`, composing `b |-> -27 * b` twice gives `(-27) * (-27 * b) = 3^6 * b`,
and under the isomorphism `(X, Y) = (9 * x, 27 * y)`, `Y^2 = X^3 + 3^6 * b` pulls back to `y^2 = x^3 + b`.
-/

theorem velu_dual_3isogeny_scaling
    {R : Type*} [CommRing R] (b x y : R)
    (hE : y ^ 2 = x ^ 3 + b) :
    (-27 : R) * (-27 * b) = 3 ^ 6 * b ∧
    (27 * y) ^ 2 = (9 * x) ^ 3 + 3 ^ 6 * b := by
  constructor
  · ring
  · calc (27 * y) ^ 2 = 3 ^ 6 * y ^ 2 := by ring
      _ = 3 ^ 6 * (x ^ 3 + b) := by rw [hE]
      _ = (9 * x) ^ 3 + 3 ^ 6 * b := by ring
