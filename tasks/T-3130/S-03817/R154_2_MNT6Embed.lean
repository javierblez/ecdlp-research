import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R154.2: MNT6 Polynomial Order & Phi_6(p) Embedding-Degree-6 Factorization
Over any commutative ring `R`, `p(x) + 1 - t(x) = 4*x^2 + 2*x + 1` and
`p(x)^2 - p(x) + 1 = (4*x^2 + 2*x + 1) * (4*x^2 - 2*x + 1)`.
-/

theorem mnt6_embedding_deg6 {R : Type*} [CommRing R] (x : R) :
    ((4 * x ^ 2 + 1) + 1 - (1 - 2 * x) = 4 * x ^ 2 + 2 * x + 1) ∧
    ((4 * x ^ 2 + 1) ^ 2 - (4 * x ^ 2 + 1) + 1 =
      (4 * x ^ 2 + 2 * x + 1) * (4 * x ^ 2 - 2 * x + 1)) := by
  exact ⟨by ring, by ring⟩
