import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R153.2: BLS12-381 Cyclotomic Embedding-Degree-12 Factorization
Over any commutative ring `R`, `u^12 - 1 = (u^4 - u^2 + 1) * (u^8 + u^6 - u^2 - 1)`.
-/

theorem bls12_phi12_divides_u12 {R : Type*} [CommRing R] (u : R) :
    u ^ 12 - 1 = (u ^ 4 - u ^ 2 + 1) * (u ^ 8 + u ^ 6 - u ^ 2 - 1) := by
  ring
