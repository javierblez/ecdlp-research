import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R154.1: MNT4 Polynomial Order & Phi_4(p) Embedding-Degree-4 Factorization
Over any commutative ring `R`, `p(x) + 1 - t(x) = x^2 + 1` and
`p(x)^2 + 1 = (x^2 + 1) * (x^2 + 2*x + 2)`.
-/

theorem mnt4_embedding_deg4 {R : Type*} [CommRing R] (x : R) :
    ((x ^ 2 + x + 1) + 1 - (x + 1) = x ^ 2 + 1) ∧
    ((x ^ 2 + x + 1) ^ 2 + 1 = (x ^ 2 + 1) * (x ^ 2 + 2 * x + 2)) := by
  exact ⟨by ring, by ring⟩
