import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B101G_2

/-- `Waters` (EUROCRYPT 2005) Standard-Model Pairing IBE & Signature: Decryption Completeness,
    Randomized `L`-Signature Batching & Programming-Mode Trapdoor Cancellation Theorem. -/
theorem waters_standard_model_ibe_and_signature
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h2_addL : ∀ (a b : F) (Q : G2), smul2 (a + b) Q = smul2 a Q + smul2 b Q)
    (h2_addR : ∀ (a : F) (Q1 Q2 : G2), smul2 a (Q1 + Q2) = smul2 a Q1 + smul2 a Q2)
    (h2_mul : ∀ (a b : F) (Q : G2), smul2 (a * b) Q = smul2 a (smul2 b Q))
    (h2_one : ∀ (Q : G2), smul2 1 Q = Q)
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_addR : ∀ (a : F) (Z1 Z2 : GT), smulT a (Z1 + Z2) = smulT a Z1 + smulT a Z2)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (e : G1 → G2 → GT)
    (he_addL : ∀ (P1 P2 : G1) (Q : G2), e (P1 + P2) Q = e P1 Q + e P2 Q)
    (he_addR : ∀ (P : G1) (Q1 Q2 : G2), e P (Q1 + Q2) = e P Q1 + e P Q2)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q))
    (n : ℕ) (G1_g : G1) (G2_g : G2) (U1_0 : G1) (U2_0 : G2) (U1 : ℕ → G1) (U2 : ℕ → G2)
    (hU0 : e U1_0 G2_g = e G1_g U2_0)
    (hUi : ∀ i < n, e (U1 i) G2_g = e G1_g (U2 i)) :
    let F1 := fun (idv : ℕ → F) => U1_0 + ∑ i ∈ Finset.range n, smul1 (idv i) (U1 i)
    let F2 := fun (idv : ℕ → F) => U2_0 + ∑ i ∈ Finset.range n, smul2 (idv i) (U2 i)
    (∀ (α r s : F) (idv : ℕ → F) (M : GT),
      let d1 := smul2 α G2_g + smul2 r (F2 idv)
      let d2 := smul2 r G2_g
      let C0 := M + smulT s (e (smul1 α G1_g) G2_g)
      let C1 := smul1 s G1_g
      let C2 := smul1 s (F1 idv)
      C0 - (e C1 d1 - e C2 d2) = M) ∧
    (∀ (L : ℕ) (α : F) (msgs : ℕ → ℕ → F) (rs ws : ℕ → F),
      let S1 := fun j => smul2 α G2_g + smul2 (rs j) (F2 (msgs j))
      let S2 := fun j => smul2 (rs j) G2_g
      (∀ j, e G1_g (S1 j) - e (F1 (msgs j)) (S2 j) = e (smul1 α G1_g) G2_g) ∧
      e G1_g (∑ j ∈ Finset.range L, smul2 (ws j) (S1 j)) -
        (∑ j ∈ Finset.range L, e (F1 (msgs j)) (smul2 (ws j) (S2 j))) =
        smulT (∑ j ∈ Finset.range L, ws j) (e (smul1 α G1_g) G2_g)) ∧
    (∀ (α r x0 y0 J_inv : F) (x y idv : ℕ → F),
      U2_0 = smul2 x0 G2_g + smul2 y0 (smul2 α G2_g) →
      (∀ i < n, U2 i = smul2 (x i) G2_g + smul2 (y i) (smul2 α G2_g)) →
      let K_id := x0 + ∑ i ∈ Finset.range n, idv i * x i
      let J_id := y0 + ∑ i ∈ Finset.range n, idv i * y i
      J_inv * J_id = 1 →
      smul2 α G2_g + smul2 (r - J_inv) (F2 idv) = smul2 r (F2 idv) - smul2 (J_inv * K_id) G2_g) := by
  intro F1 F2
  have h2_zeroL : ∀ Q : G2, smul2 0 Q = 0 := fun Q => by
    have h := h2_addL 0 0 Q; rw [add_zero] at h
    exact add_left_cancel (a := smul2 0 Q) (by rw [add_zero]; exact h.symm)
  have h2_negL : ∀ (a : F) (Q : G2), smul2 (-a) Q = -smul2 a Q := fun a Q => by
    apply eq_neg_of_add_eq_zero_left; rw [← h2_addL, neg_add_cancel, h2_zeroL]
  have h2_subL : ∀ (a b : F) (Q : G2), smul2 (a - b) Q = smul2 a Q - smul2 b Q := fun a b Q => by
    rw [sub_eq_add_neg, h2_addL, h2_negL, ← sub_eq_add_neg]
  have h2_sumL : ∀ (M : ℕ) (f : ℕ → F) (Q : G2),
      (∑ i ∈ Finset.range M, smul2 (f i) Q) = smul2 (∑ i ∈ Finset.range M, f i) Q := by
    intro M f Q
    induction M with
    | zero => simp [h2_zeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← h2_addL]
  have hT_zeroL : ∀ Z : GT, smulT 0 Z = 0 := fun Z => by
    have h := hT_addL 0 0 Z; rw [add_zero] at h
    exact add_left_cancel (a := smulT 0 Z) (by rw [add_zero]; exact h.symm)
  have hT_sumL : ∀ (M : ℕ) (f : ℕ → F) (Z : GT),
      (∑ i ∈ Finset.range M, smulT (f i) Z) = smulT (∑ i ∈ Finset.range M, f i) Z := by
    intro M f Z
    induction M with
    | zero => simp [hT_zeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← hT_addL]
  have he_zeroL : ∀ Q : G2, e 0 Q = 0 := fun Q => by
    have h := he_addL 0 0 Q; rw [add_zero] at h
    exact add_left_cancel (a := e 0 Q) (by rw [add_zero]; exact h.symm)
  have he_zeroR : ∀ P : G1, e P 0 = 0 := fun P => by
    have h := he_addR P 0 0; rw [add_zero] at h
    exact add_left_cancel (a := e P 0) (by rw [add_zero]; exact h.symm)
  have he_sumL : ∀ (M : ℕ) (f : ℕ → G1) (Q : G2),
      e (∑ i ∈ Finset.range M, f i) Q = ∑ i ∈ Finset.range M, e (f i) Q := by
    intro M f Q
    induction M with
    | zero => simp [he_zeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, he_addL, ih]
  have he_sumR : ∀ (M : ℕ) (P : G1) (g : ℕ → G2),
      e P (∑ i ∈ Finset.range M, g i) = ∑ i ∈ Finset.range M, e P (g i) := by
    intro M P g
    induction M with
    | zero => simp [he_zeroR]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, he_addR, ih]
  have hF_pair : ∀ idv : ℕ → F, e (F1 idv) G2_g = e G1_g (F2 idv) := fun idv => by
    dsimp only [F1, F2]
    rw [he_addL, he_addR, hU0, he_sumL, he_sumR]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [he_smulL, he_smulR, hUi i (Finset.mem_range.mp hi)]
  refine ⟨?_, ?_, ?_⟩
  · intro α r s idv M d1 d2 C0 C1 C2
    dsimp only [d1, d2, C0, C1, C2]
    rw [he_addR, he_smulL, he_smulL, he_smulL, he_smulR, he_smulR, he_smulR, he_smulL,
      ← hT_mul, ← hT_mul, ← hT_mul, mul_comm s r, hF_pair idv]
    abel
  · intro L α msgs rs ws S1 S2
    have h1 : ∀ j, e G1_g (S1 j) - e (F1 (msgs j)) (S2 j) = e (smul1 α G1_g) G2_g := fun j => by
      dsimp only [S1, S2]
      rw [he_addR, he_smulR, he_smulR, he_smulR, he_smulL, hF_pair (msgs j)]
      abel
    refine ⟨h1, ?_⟩
    rw [he_sumR, ← Finset.sum_sub_distrib, ← hT_sumL]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [he_smulR, he_smulR, ← h1 j]
    have hsubT : ∀ (a : F) (Z1 Z2 : GT), smulT a (Z1 - Z2) = smulT a Z1 - smulT a Z2 := fun a Z1 Z2 => by
      have hnegT : smulT a (-Z2) = -smulT a Z2 := by
        apply eq_neg_of_add_eq_zero_left
        rw [← hT_addR, neg_add_cancel]
        have hz := hT_addR a 0 0; rw [add_zero] at hz
        exact add_left_cancel (a := smulT a 0) (by rw [add_zero]; exact hz.symm)
      rw [sub_eq_add_neg, hT_addR, hnegT, ← sub_eq_add_neg]
    rw [hsubT]
  · intro α r x0 y0 J_inv x y idv hU20 hU2i K_id J_id hJ
    have hF2 : F2 idv = smul2 K_id G2_g + smul2 J_id (smul2 α G2_g) := by
      dsimp only [F2, K_id, J_id]
      have hsum_split : (∑ i ∈ Finset.range n, smul2 (idv i) (U2 i)) =
          smul2 (∑ i ∈ Finset.range n, idv i * x i) G2_g +
          smul2 (∑ i ∈ Finset.range n, idv i * y i) (smul2 α G2_g) := by
        rw [← h2_sumL, ← h2_sumL, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hU2i i (Finset.mem_range.mp hi), h2_addR, ← h2_mul, ← h2_mul]
      rw [hU20, hsum_split, h2_addL, h2_addL]
      abel
    rw [h2_subL]
    have hJterm : smul2 J_inv (F2 idv) = smul2 (J_inv * K_id) G2_g + smul2 α G2_g := by
      rw [hF2, h2_addR, ← h2_mul, ← h2_mul, hJ, h2_one]
    rw [hJterm]
    abel

end B101G_2
