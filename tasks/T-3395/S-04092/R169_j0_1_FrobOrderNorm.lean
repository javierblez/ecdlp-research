import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R169_j0.1: Eisenstein Frobenius Group-Order Norm Identity N(pi - 1) = p + 1 - t
Proves over any `CommRing R` that for `pi = a + b*omega` with norm `p = a^2 + a*b + b^2`
and trace `t = 2*a + b`, `N(pi - 1) = (a - 1)^2 + (a - 1)*b + b^2 = p + 1 - t`.
-/

theorem frobenius_eisenstein_order_norm {R : Type*} [CommRing R] (a b : R) :
    (a - 1) ^ 2 + (a - 1) * b + b ^ 2 = (a ^ 2 + a * b + b ^ 2) + 1 - (2 * a + b) := by
  ring
