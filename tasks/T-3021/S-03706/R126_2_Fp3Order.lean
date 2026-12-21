import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R126.2: Cubic Extension-Field Order Factorization #E(F_p) | #E(F_{p^3})
From the Lucas Frobenius trace `t_3 = t^3 - 3*p*t`, `#E(F_{p^3}) = p^3 + 1 - t_3` factors
identically as `(p + 1 - t) * (p^2 + p + 1 + t * (p + 1) + t^2)` over any commutative ring `R`.
-/

theorem frobenius_fp3_order_factorization
    {R : Type*} [CommRing R] (p t : R) :
    p ^ 3 + 1 - (t ^ 3 - 3 * p * t) =
      (p + 1 - t) * (p ^ 2 - p + 1 + t * (p + 1) + t ^ 2) := by
  ring
