import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R154_j0.2: Embedding-Degree k=6 Divisibility p^3 + 1 & p^6 - 1 (BW6-761)
Over any commutative ring `R`, if `p^2 - p + 1 = m * r`, then
`p^3 + 1 = (p + 1) * m * r` and `p^6 - 1 = (p^3 - 1) * (p + 1) * m * r`.
-/

theorem bw6_k6_embedding_div {R : Type*} [CommRing R] (p r m : R)
    (hphi : p ^ 2 - p + 1 = m * r) :
    (p ^ 3 + 1 = (p + 1) * m * r) ∧
    (p ^ 6 - 1 = (p ^ 3 - 1) * (p + 1) * m * r) := by
  constructor
  · calc p ^ 3 + 1 = (p + 1) * (p ^ 2 - p + 1) := by ring
      _ = (p + 1) * (m * r) := by rw [hphi]
      _ = (p + 1) * m * r := by ring
  · calc p ^ 6 - 1 = (p ^ 3 - 1) * (p + 1) * (p ^ 2 - p + 1) := by ring
      _ = (p ^ 3 - 1) * (p + 1) * (m * r) := by rw [hphi]
      _ = (p ^ 3 - 1) * (p + 1) * m * r := by ring
