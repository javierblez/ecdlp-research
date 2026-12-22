import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B126G_1

/-- `Maurer` (2009) Unified One-Way Group-Homomorphism `Σ`-Protocol & `Katz-Wang` (CCS 2003)
    Tightly-Secure Twin-Base `DDH` Signatures: Completeness, `HVZK` & Special Soundness Theorem. -/
theorem maurer09_sigma_and_katz_wang_sigs
    {F X Y G : Type*} [CommRing F] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup G]
    (smulX : F → X → X) (smulY : F → Y → Y) (smulG : F → G → G)
    (hY_addL : ∀ (a b : F) (y : Y), smulY (a + b) y = smulY a y + smulY b y)
    (hY_mul : ∀ (a b : F) (y : Y), smulY (a * b) y = smulY a (smulY b y))
    (hY_one : ∀ (y : Y), smulY 1 y = y)
    (hG_addL : ∀ (a b : F) (P : G), smulG (a + b) P = smulG a P + smulG b P)
    (hG_mul : ∀ (a b : F) (P : G), smulG (a * b) P = smulG a (smulG b P))
    (hG_one : ∀ (P : G), smulG 1 P = P)
    (φ : X → Y)
    (hφ_add : ∀ x1 x2 : X, φ (x1 + x2) = φ x1 + φ x2)
    (hφ_smul : ∀ (a : F) (x : X), φ (smulX a x) = smulY a (φ x)) :
    (∀ (r w : X) (c : F),
      φ (r + smulX c w) = φ r + smulY c (φ w)) ∧
    (∀ (z : X) (y : Y) (c : F),
      let A := φ z - smulY c y
      φ z = A + smulY c y) ∧
    (∀ (A y : Y) (z1 z2 : X) (c1 c2 inv : F),
      φ z1 = A + smulY c1 y →
      φ z2 = A + smulY c2 y →
      inv * (c1 - c2) = 1 →
      φ (smulX inv (z1 - z2)) = y) ∧
    (∀ (x k c : F) (G1 G2 : G),
      let Y1 := smulG x G1; let Y2 := smulG x G2
      let A1 := smulG k G1; let A2 := smulG k G2
      let z := k + c * x
      smulG z G1 = A1 + smulG c Y1 ∧ smulG z G2 = A2 + smulG c Y2) ∧
    (∀ (G1 G2 Y1 Y2 A1 A2 : G) (z1 z2 c1 c2 inv : F),
      smulG z1 G1 = A1 + smulG c1 Y1 →
      smulG z1 G2 = A2 + smulG c1 Y2 →
      smulG z2 G1 = A1 + smulG c2 Y1 →
      smulG z2 G2 = A2 + smulG c2 Y2 →
      inv * (c1 - c2) = 1 →
      let w := inv * (z1 - z2)
      smulG w G1 = Y1 ∧ smulG w G2 = Y2) := by
  have hY_zeroL : ∀ y : Y, smulY 0 y = 0 := fun y => by
    have h := hY_addL 0 0 y; rw [add_zero] at h
    exact add_left_cancel (a := smulY 0 y) (by rw [add_zero]; exact h.symm)
  have hY_negL : ∀ (a : F) (y : Y), smulY (-a) y = -smulY a y := fun a y => by
    apply eq_neg_of_add_eq_zero_left; rw [← hY_addL, neg_add_cancel, hY_zeroL]
  have hY_subL : ∀ (a b : F) (y : Y), smulY (a - b) y = smulY a y - smulY b y := fun a b y => by
    rw [sub_eq_add_neg, hY_addL, hY_negL, ← sub_eq_add_neg]
  have hφ_zero : φ 0 = 0 := by
    have h := hφ_add 0 0; rw [add_zero] at h
    exact add_left_cancel (a := φ 0) (by rw [add_zero]; exact h.symm)
  have hφ_neg : ∀ x : X, φ (-x) = -φ x := fun x => by
    apply eq_neg_of_add_eq_zero_left; rw [← hφ_add, neg_add_cancel, hφ_zero]
  have hφ_sub : ∀ x1 x2 : X, φ (x1 - x2) = φ x1 - φ x2 := fun x1 x2 => by
    rw [sub_eq_add_neg, hφ_add, hφ_neg, ← sub_eq_add_neg]
  have hG_zeroL : ∀ P : G, smulG 0 P = 0 := fun P => by
    have h := hG_addL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smulG 0 P) (by rw [add_zero]; exact h.symm)
  have hG_negL : ∀ (a : F) (P : G), smulG (-a) P = -smulG a P := fun a P => by
    apply eq_neg_of_add_eq_zero_left; rw [← hG_addL, neg_add_cancel, hG_zeroL]
  have hG_subL : ∀ (a b : F) (P : G), smulG (a - b) P = smulG a P - smulG b P := fun a b P => by
    rw [sub_eq_add_neg, hG_addL, hG_negL, ← sub_eq_add_neg]
  have hG_ext : ∀ (B Y A : G) (z1 z2 c1 c2 inv : F),
      smulG z1 B = A + smulG c1 Y → smulG z2 B = A + smulG c2 Y → inv * (c1 - c2) = 1 →
      smulG (inv * (z1 - z2)) B = Y := by
    intro B Y A z1 z2 c1 c2 inv h1 h2 hinv
    have hdiff : smulG (z1 - z2) B = smulG (c1 - c2) Y := by
      rw [hG_subL, h1, h2, hG_subL]; abel
    rw [hG_mul, hdiff, ← hG_mul, hinv, hG_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r w c; rw [hφ_add, hφ_smul]
  · intro z y c A; dsimp only [A]; abel
  · intro A y z1 z2 c1 c2 inv h1 h2 hinv
    rw [hφ_smul, hφ_sub, h1, h2]
    have hdiff : (A + smulY c1 y) - (A + smulY c2 y) = smulY (c1 - c2) y := by
      rw [hY_subL]; abel
    rw [hdiff, ← hY_mul, hinv, hY_one]
  · intro x k c G1 G2 Y1 Y2 A1 A2 z
    dsimp only [Y1, Y2, A1, A2, z]
    exact ⟨by rw [hG_addL, hG_mul], by rw [hG_addL, hG_mul]⟩
  · intro G1 G2 Y1 Y2 A1 A2 z1 z2 c1 c2 inv h11 h12 h21 h22 hinv w
    exact ⟨hG_ext G1 Y1 A1 z1 z2 c1 c2 inv h11 h21 hinv,
           hG_ext G2 Y2 A2 z1 z2 c1 c2 inv h12 h22 hinv⟩

end B126G_1
