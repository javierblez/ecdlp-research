import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B37E_1

def okVerify {G : Type*} [AddCommGroup G] (G0 H0 Y R : G) (c s1 s2 : ℤ) : Prop :=
  s1 • G0 + s2 • H0 = R + c • Y

/-- Okamoto-Schnorr (CRYPTO 1992 / Abe 2001) Blind Signature Completeness & Information-Theoretic
    Perfect-Unlinkability Bijection Theorem over ANY `AddCommGroup G`. -/
theorem okamoto_schnorr_blind_signature_and_unlinkability {G : Type*} [AddCommGroup G]
    (G0 H0 : G) (x1 x2 : ℤ) :
    let Y := x1 • G0 + x2 • H0
    (∀ k1 k2 α1 α2 β c' : ℤ,
      let R := k1 • G0 + k2 • H0
      let R' := R + α1 • G0 + α2 • H0 + β • Y
      let c := c' + β
      let s1 := k1 + c * x1
      let s2 := k2 + c * x2
      okVerify G0 H0 Y R' c' (s1 + α1) (s2 + α2)) ∧
    (∀ (R R' : G) (c s1 s2 c' s1' s2' : ℤ),
      okVerify G0 H0 Y R c s1 s2 →
      okVerify G0 H0 Y R' c' s1' s2' →
      ∃! t : ℤ × ℤ × ℤ,
        c = c' + t.2.2 ∧ s1' = s1 + t.1 ∧ s2' = s2 + t.2.1 ∧
        R' = R + t.1 • G0 + t.2.1 • H0 + t.2.2 • Y) := by
  dsimp only
  set Y := x1 • G0 + x2 • H0
  constructor
  · intro k1 k2 α1 α2 β c'
    unfold okVerify
    rw [zsmul_add, zsmul_add, add_zsmul, add_zsmul, add_zsmul, add_zsmul,
        add_mul, add_mul, add_zsmul, add_zsmul,
        ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    abel
  · intro R R' c s1 s2 c' s1' s2' h1 h2
    unfold okVerify at h1 h2
    refine ⟨(s1' - s1, s2' - s2, c - c'), ?_, ?_⟩
    · refine ⟨by ring, by ring, by ring, ?_⟩
      have hR : R = s1 • G0 + s2 • H0 - c • Y := by rw [h1]; abel
      have hR' : R' = s1' • G0 + s2' • H0 - c' • Y := by rw [h2]; abel
      rw [hR, hR', sub_zsmul, sub_zsmul, sub_zsmul]
      abel
    · rintro ⟨α1, α2, β⟩ ⟨hc, hs1, hs2, _⟩
      dsimp only at hc hs1 hs2
      apply Prod.ext
      · dsimp only; omega
      · apply Prod.ext <;> (dsimp only; omega)

end B37E_1
