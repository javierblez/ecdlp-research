import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B54E_2

/-- Schnorr / EdDSA Multi-Session Nonce Security Dichotomy over ANY `Field F`:
    Exact Reused-Nonce Extraction, Affine-Related-Nonce Extraction & Hedged-Nonce Transcript Independence. -/
theorem schnorr_reused_and_related_nonce_vs_hedged_independence {F : Type*} [Field F] :
    (∀ (x k1 k2 c1 c2 s1 s2 : F),
      s1 = k1 + c1 * x → s2 = k2 + c2 * x → k1 = k2 → c1 ≠ c2 →
      x = (s1 - s2) / (c1 - c2) ∧ k1 = (c1 * s2 - c2 * s1) / (c1 - c2)) ∧
    (∀ (x k1 k2 a b c1 c2 s1 s2 : F),
      s1 = k1 + c1 * x → s2 = k2 + c2 * x → k2 = a * k1 + b → c2 ≠ a * c1 →
      x = (s2 - a * s1 - b) / (c2 - a * c1)) ∧
    (∀ (c1 s1 c2 s2 x' : F),
      ∃! p : F × F, s1 = p.1 + c1 * x' ∧ s2 = p.2 + c2 * x') := by
  refine ⟨?_, ?_, ?_⟩
  · intro x k1 k2 c1 c2 s1 s2 h1 h2 hk hne
    have hcd : c1 - c2 ≠ 0 := sub_ne_zero.mpr hne
    rw [h1, h2, hk]
    constructor
    · field_simp [hcd]; ring
    · field_simp [hcd]; ring
  · intro x k1 k2 a b c1 c2 s1 s2 h1 h2 hk hne
    have hcd : c2 - a * c1 ≠ 0 := sub_ne_zero.mpr hne
    rw [h1, h2, hk]
    field_simp [hcd]; ring
  · intro c1 s1 c2 s2 x'
    refine ⟨(s1 - c1 * x', s2 - c2 * x'), ⟨by ring, by ring⟩, ?_⟩
    rintro ⟨k1', k2'⟩ ⟨h1, h2⟩
    apply Prod.ext
    · calc k1' = (k1' + c1 * x') - c1 * x' := by ring
        _ = s1 - c1 * x' := by rw [← h1]
    · calc k2' = (k2' + c2 * x') - c2 * x' := by ring
        _ = s2 - c2 * x' := by rw [← h2]

end B54E_2
