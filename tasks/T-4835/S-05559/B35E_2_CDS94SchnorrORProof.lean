import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B35E_2

def cdsVerify {G : Type*} [AddCommGroup G] (G0 Y0 Y1 A0 A1 : G) (c c0 c1 z0 z1 : ℤ) : Prop :=
  c0 + c1 = c ∧ z0 • G0 = A0 + c0 • Y0 ∧ z1 • G0 = A1 + c1 • Y1

private lemma extract_dl {G : Type*} [AddCommGroup G] (G0 Y A : G) (q c c' z z' u v : ℤ)
    (hq : ∀ P : G, q • P = 0)
    (h1 : z • G0 = A + c • Y) (h2 : z' • G0 = A + c' • Y)
    (hinv : u * (c - c') + v * q = 1) :
    (u * (z - z')) • G0 = Y := by
  have hdiff : (z - z') • G0 = (c - c') • Y := by
    rw [sub_zsmul, sub_zsmul, h1, h2]; abel
  calc (u * (z - z')) • G0 = u • ((z - z') • G0) := mul_zsmul G0 u (z - z')
    _ = u • ((c - c') • Y) := by rw [hdiff]
    _ = (u * (c - c')) • Y := (mul_zsmul Y u (c - c')).symm
    _ = (u * (c - c')) • Y + (v * q) • Y := by rw [mul_zsmul Y v q, hq Y, zsmul_zero, add_zero]
    _ = (u * (c - c') + v * q) • Y := (add_zsmul Y _ _).symm
    _ = (1 : ℤ) • Y := by rw [hinv]
    _ = Y := one_zsmul Y

/-- Cramer-Damgård-Schoenmakers (CRYPTO 1994) Schnorr Disjunctive OR-Proof Left/Right Completeness
    & 2-Transcript Special-Soundness Witness Extraction Theorem over ANY `AddCommGroup G`. -/
theorem cds94_schnorr_or_proof_completeness_and_soundness {G : Type*} [AddCommGroup G]
    (G0 Y0 Y1 : G) (q : ℤ) (hq : ∀ P : G, q • P = 0) :
    (∀ (w0 k0 c c1 z1 : ℤ), Y0 = w0 • G0 →
      cdsVerify G0 Y0 Y1 (k0 • G0) (z1 • G0 - c1 • Y1) c (c - c1) c1 (k0 + (c - c1) * w0) z1) ∧
    (∀ (w1 k1 c c0 z0 : ℤ), Y1 = w1 • G0 →
      cdsVerify G0 Y0 Y1 (z0 • G0 - c0 • Y0) (k1 • G0) c c0 (c - c0) z0 (k1 + (c - c0) * w1)) ∧
    (∀ (A0 A1 : G) (c c' c0 c1 z0 z1 c0' c1' z0' z1' : ℤ),
      cdsVerify G0 Y0 Y1 A0 A1 c c0 c1 z0 z1 →
      cdsVerify G0 Y0 Y1 A0 A1 c' c0' c1' z0' z1' →
      c ≠ c' →
      (c0 ≠ c0' ∧ ∀ u v : ℤ, u * (c0 - c0') + v * q = 1 → (u * (z0 - z0')) • G0 = Y0) ∨
      (c1 ≠ c1' ∧ ∀ u v : ℤ, u * (c1 - c1') + v * q = 1 → (u * (z1 - z1')) • G0 = Y1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w0 k0 c c1 z1 hY0
    refine ⟨by ring, ?_, by abel⟩
    rw [hY0, add_zsmul, ← mul_zsmul]
  · intro w1 k1 c c0 z0 hY1
    refine ⟨by ring, by abel, ?_⟩
    rw [hY1, add_zsmul, ← mul_zsmul]
  · intro A0 A1 c c' c0 c1 z0 z1 c0' c1' z0' z1' ⟨hs1, ha1, hb1⟩ ⟨hs2, ha2, hb2⟩ hne
    by_cases h0 : c0 ≠ c0'
    · exact Or.inl ⟨h0, fun u v hinv => extract_dl G0 Y0 A0 q c0 c0' z0 z0' u v hq ha1 ha2 hinv⟩
    · have h1 : c1 ≠ c1' := by omega
      exact Or.inr ⟨h1, fun u v hinv => extract_dl G0 Y1 A1 q c1 c1' z1 z1' u v hq hb1 hb2 hinv⟩

end B35E_2
