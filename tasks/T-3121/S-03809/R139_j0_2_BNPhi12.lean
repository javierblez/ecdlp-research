import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R139_j0.2: Barreto-Naehrig Phi_12(6*u^2) Embedding-Degree-12 Factorization
Over any commutative ring `R`, `(6*u^2)^4 - (6*u^2)^2 + 1 = n(u) * n(-u)`.
-/

theorem bn_embedding_deg12_div {R : Type*} [CommRing R] (u : R) :
    (6 * u ^ 2) ^ 4 - (6 * u ^ 2) ^ 2 + 1 =
      (36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1) *
        (36 * u ^ 4 - 36 * u ^ 3 + 18 * u ^ 2 - 6 * u + 1) := by
  ring
