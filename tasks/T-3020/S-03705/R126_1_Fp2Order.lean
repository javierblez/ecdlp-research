import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R126.1: Extension-Field Order Factorization #E(F_{p^2}) = #E(F_p) * #E'(F_p)
From the Frobenius trace `t_2 = t^2 - 2*p`, `#E(F_{p^2}) = p^2 + 1 - t_2` factors identically
as `(p + 1 - t) * (p + 1 + t) = #E(F_p) * #E'(F_p)` over any commutative ring `R`.
-/

theorem frobenius_fp2_order_factorization
    {R : Type*} [CommRing R] (p t : R) :
    p ^ 2 + 1 - (t ^ 2 - 2 * p) = (p + 1 - t) * (p + 1 + t) := by
  ring
