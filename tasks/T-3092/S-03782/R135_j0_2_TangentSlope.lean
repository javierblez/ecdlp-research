import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R135_j0.2: Exact Affine Tangent Doubling Closure on y^2 = x^3 + b
Over any commutative ring `R`, if `y^2 = x^3 + b` and `2 * y * lam = 3 * x^2`,
then `(x3, y3) = (lam^2 - 2*x, lam*(x - x3) - y)` lies exactly on `y3^2 = x3^3 + b`.
-/

theorem j0_tangent_vieta_double {R : Type*} [CommRing R] (b x y lam : R)
    (hcur : y ^ 2 = x ^ 3 + b) (htan : 2 * y * lam = 3 * x ^ 2) :
    (lam * (x - (lam ^ 2 - 2 * x)) - y) ^ 2 = (lam ^ 2 - 2 * x) ^ 3 + b := by
  have hdiff : (lam * (x - (lam ^ 2 - 2 * x)) - y) ^ 2 - ((lam ^ 2 - 2 * x) ^ 3 + b) = 0 := by
    calc (lam * (x - (lam ^ 2 - 2 * x)) - y) ^ 2 - ((lam ^ 2 - 2 * x) ^ 3 + b)
        = (y ^ 2 - (x ^ 3 + b)) + (lam ^ 2 - 3 * x) * (2 * y * lam - 3 * x ^ 2) := by ring
      _ = (x ^ 3 + b - (x ^ 3 + b)) + (lam ^ 2 - 3 * x) * (3 * x ^ 2 - 3 * x ^ 2) := by rw [hcur, htan]
      _ = 0 := by ring
  calc (lam * (x - (lam ^ 2 - 2 * x)) - y) ^ 2
      = ((lam * (x - (lam ^ 2 - 2 * x)) - y) ^ 2 - ((lam ^ 2 - 2 * x) ^ 3 + b)) +
          ((lam ^ 2 - 2 * x) ^ 3 + b) := by ring
    _ = 0 + ((lam ^ 2 - 2 * x) ^ 3 + b) := by rw [hdiff]
    _ = (lam ^ 2 - 2 * x) ^ 3 + b := by ring
