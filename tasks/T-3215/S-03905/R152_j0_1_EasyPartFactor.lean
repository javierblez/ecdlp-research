import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R152_j0.1: Pairing Final-Exponentiation Easy/Hard Factorization
Over any commutative ring `R`,
`(p^6 - 1) * (p^2 + 1) * (p^4 - p^2 + 1) = p^12 - 1`.
-/

theorem final_exp_easy_hard_factor {R : Type*} [CommRing R] (p : R) :
    (p ^ 6 - 1) * (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1) = p ^ 12 - 1 := by
  ring
