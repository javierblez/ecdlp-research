import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R144_j0.3: Final-Exponentiation p^12 - 1 Easy/Hard Factorization
Over any commutative ring `R`, `p^12 - 1 = (p^6 - 1) * (p^2 + 1) * (p^4 - p^2 + 1)`.
-/

theorem final_exp_easy_factor {R : Type*} [CommRing R] (p : R) :
    p ^ 12 - 1 = (p ^ 6 - 1) * (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1) := by
  ring
