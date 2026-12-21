import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R154_j0.1: Embedding-Degree k=6 Cyclotomic Factorization (BW6-761)
Over any commutative ring `R`,
`(p^3 - 1) * (p + 1) * (p^2 - p + 1) = p^6 - 1`.
-/

theorem bw6_k6_cyclotomic_factor {R : Type*} [CommRing R] (p : R) :
    (p ^ 3 - 1) * (p + 1) * (p ^ 2 - p + 1) = p ^ 6 - 1 := by
  ring
