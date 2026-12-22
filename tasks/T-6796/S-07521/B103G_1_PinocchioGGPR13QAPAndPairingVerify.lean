import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B103G_1

/-- `Pinocchio` / `GGPR13` (IEEE S&P 2013 / EUROCRYPT 2013) Zero-Knowledge QAP Pairing SNARK:
    Blinded QAP Divisibility, Public/Private Wire Split & `α`/`β`/`γ` Pairing Consistency Theorem. -/
theorem pinocchio_ggpr13_qap_and_pairing_verify
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (e : G1 → G2 → GT)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (A B C h t δa δb δc : F) (G1_g : G1) (G2_g : G2),
      A * B - C = h * t →
      let Ab := A + δa * t
      let Bb := B + δb * t
      let Cb := C + δc * t
      let hb := h + δa * B + δb * A + δa * δb * t - δc
      Ab * Bb - Cb = hb * t ∧
      e (smul1 Ab G1_g) (smul2 Bb G2_g) - e (smul1 Cb G1_g) G2_g =
        e (smul1 hb G1_g) (smul2 t G2_g)) ∧
    (∀ (l m : ℕ) (w vA vB vC : ℕ → F) (α β γ : F) (G1_g : G1) (G2_g : G2),
      l ≤ m →
      let A_io := ∑ i ∈ Finset.range l, w i * vA i
      let A_mid := ∑ i ∈ Finset.range (m - l), w (l + i) * vA (l + i)
      let B_io := ∑ i ∈ Finset.range l, w i * vB i
      let B_mid := ∑ i ∈ Finset.range (m - l), w (l + i) * vB (l + i)
      let C_io := ∑ i ∈ Finset.range l, w i * vC i
      let C_mid := ∑ i ∈ Finset.range (m - l), w (l + i) * vC (l + i)
      (∑ i ∈ Finset.range m, w i * vA i) = A_io + A_mid ∧
      (∑ i ∈ Finset.range m, w i * vB i) = B_io + B_mid ∧
      (∑ i ∈ Finset.range m, w i * vC i) = C_io + C_mid ∧
      e (smul1 (α * A_mid) G1_g) G2_g = e (smul1 A_mid G1_g) (smul2 α G2_g) ∧
      e (smul1 (α * B_mid) G1_g) G2_g = e (smul1 B_mid G1_g) (smul2 α G2_g) ∧
      e (smul1 (α * C_mid) G1_g) G2_g = e (smul1 C_mid G1_g) (smul2 α G2_g) ∧
      e (smul1 (β * (A_mid + B_mid + C_mid)) G1_g) (smul2 γ G2_g) =
        e (smul1 (A_mid + B_mid + C_mid) G1_g) (smul2 (β * γ) G2_g)) := by
  have hT_zeroL : ∀ Z : GT, smulT 0 Z = 0 := fun Z => by
    have h := hT_addL 0 0 Z; rw [add_zero] at h
    exact add_left_cancel (a := smulT 0 Z) (by rw [add_zero]; exact h.symm)
  have hT_negL : ∀ (a : F) (Z : GT), smulT (-a) Z = -smulT a Z := fun a Z => by
    apply eq_neg_of_add_eq_zero_left; rw [← hT_addL, neg_add_cancel, hT_zeroL]
  have hT_subL : ∀ (a b : F) (Z : GT), smulT (a - b) Z = smulT a Z - smulT b Z := fun a b Z => by
    rw [sub_eq_add_neg, hT_addL, hT_negL, ← sub_eq_add_neg]
  constructor
  · intro A B C h t δa δb δc G1_g G2_g hqap Ab Bb Cb hb
    have hdiv : Ab * Bb - Cb = hb * t := by
      dsimp only [Ab, Bb, Cb, hb]
      calc (A + δa * t) * (B + δb * t) - (C + δc * t)
          = (A * B - C) + (δa * B + δb * A + δa * δb * t - δc) * t := by ring
        _ = h * t + (δa * B + δb * A + δa * δb * t - δc) * t := by rw [hqap]
        _ = (h + δa * B + δb * A + δa * δb * t - δc) * t := by ring
    refine ⟨hdiv, ?_⟩
    rw [he_smulL, he_smulR, ← hT_mul, he_smulL, ← hT_subL, he_smulL, he_smulR, ← hT_mul, hdiv]
  · intro l m w vA vB vC α β γ G1_g G2_g hlm A_io A_mid B_io B_mid C_io C_mid
    have hm : m = l + (m - l) := (Nat.add_sub_of_le hlm).symm
    have hsplitA : (∑ i ∈ Finset.range m, w i * vA i) = A_io + A_mid := by
      dsimp only [A_io, A_mid]
      conv_lhs => rw [hm]
      exact Finset.sum_range_add (fun i => w i * vA i) l (m - l)
    have hsplitB : (∑ i ∈ Finset.range m, w i * vB i) = B_io + B_mid := by
      dsimp only [B_io, B_mid]
      conv_lhs => rw [hm]
      exact Finset.sum_range_add (fun i => w i * vB i) l (m - l)
    have hsplitC : (∑ i ∈ Finset.range m, w i * vC i) = C_io + C_mid := by
      dsimp only [C_io, C_mid]
      conv_lhs => rw [hm]
      exact Finset.sum_range_add (fun i => w i * vC i) l (m - l)
    have hkoe : ∀ X : F, e (smul1 (α * X) G1_g) G2_g = e (smul1 X G1_g) (smul2 α G2_g) := fun X => by
      rw [he_smulL, he_smulL, he_smulR, ← hT_mul]
      congr 1; ring
    refine ⟨hsplitA, hsplitB, hsplitC, hkoe A_mid, hkoe B_mid, hkoe C_mid, ?_⟩
    rw [he_smulL, he_smulR, ← hT_mul, he_smulL, he_smulR, ← hT_mul]
    congr 1; ring

end B103G_1
