import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R146_j0.3: Dual 2-Torsion Factorization on Velu 2-Isogenous Curve
Over any commutative ring `R`, `X^3 + A*X^2 - 4*B*X - 4*A*B = (X + A)*(X^2 - 4*B)`.
-/

theorem velu_dual_2torsion_factor {R : Type*} [CommRing R] (A B X : R) :
    X ^ 3 + A * X ^ 2 - 4 * B * X - 4 * A * B = (X + A) * (X ^ 2 - 4 * B) := by
  ring
