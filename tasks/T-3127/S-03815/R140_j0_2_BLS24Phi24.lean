import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R140_j0.2: BLS24 Cyclotomic Embedding-Degree-24 Factorization
Over any commutative ring `R`, `u^24 - 1 = (u^8 - u^4 + 1) * (u^16 + u^12 - u^4 - 1)`.
-/

theorem bls24_phi24_divides_u24 {R : Type*} [CommRing R] (u : R) :
    u ^ 24 - 1 = (u ^ 8 - u ^ 4 + 1) * (u ^ 16 + u ^ 12 - u ^ 4 - 1) := by
  ring
