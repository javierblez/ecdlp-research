import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B49G_1

/-- Blind Schnorr Signatures: Exact Blinding/Unblinding Completeness & Information-Theoretic
    Unlinkability (Existence and Uniqueness of Blinding Factors `(α, β)` for ANY Transcript Pair). -/
theorem blind_schnorr_completeness_and_unlinkability
    {G : Type*} [AddCommGroup G] (G0 : G) :
    (∀ sk k α β c' : ℤ,
      let PK := sk • G0
      let R := k • G0
      let R' := R + α • G0 + β • PK
      let c := c' + β
      let z := k + c * sk
      let z' := z + α
      z' • G0 = R' + c' • PK) ∧
    (∀ (PK R R' : G) (c z c' z' : ℤ),
      z • G0 = R + c • PK → z' • G0 = R' + c' • PK →
      ∃ α β : ℤ,
        (R' = R + α • G0 + β • PK ∧ c = c' + β ∧ z' = z + α) ∧
        (∀ α2 β2 : ℤ, c = c' + β2 → z' = z + α2 → α2 = α ∧ β2 = β)) := by
  constructor
  · intro sk k α β c'
    dsimp only
    calc (k + (c' + β) * sk + α) • G0
        = (k + α + β * sk + c' * sk) • G0 := by congr 1; ring
      _ = k • G0 + α • G0 + (β * sk) • G0 + (c' * sk) • G0 := by
            simp only [add_zsmul]
      _ = k • G0 + α • G0 + β • (sk • G0) + c' • (sk • G0) := by
            rw [mul_zsmul, mul_zsmul]
  · intro PK R R' c z c' z' h1 h2
    refine ⟨z' - z, c - c', ⟨?_, by ring, by ring⟩, ?_⟩
    · have hR : R = z • G0 - c • PK := by rw [h1]; abel
      have hR' : R' = z' • G0 - c' • PK := by rw [h2]; abel
      rw [hR, hR', sub_zsmul, sub_zsmul]; abel
    · intro α2 β2 hc hz
      constructor
      · calc α2 = (z + α2) - z := by ring
          _ = z' - z := by rw [← hz]
      · calc β2 = (c' + β2) - c' := by ring
          _ = c - c' := by rw [← hc]

end B49G_1
