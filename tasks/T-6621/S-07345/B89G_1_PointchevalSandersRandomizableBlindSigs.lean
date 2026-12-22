import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B89G_1

/-- Pointcheval-Sanders Multi-Message Randomizable Blind Signatures & Selective-Disclosure Theorem
    (Pointcheval-Sanders, CT-RSA 2016). -/
theorem pointcheval_sanders_randomizable_blind_sigs
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h1_addL : ∀ (a b : F) (P : G1), smul1 (a + b) P = smul1 a P + smul1 b P)
    (h1_addR : ∀ (a : F) (P Q : G1), smul1 a (P + Q) = smul1 a P + smul1 a Q)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (h2_addL : ∀ (a b : F) (Q : G2), smul2 (a + b) Q = smul2 a Q + smul2 b Q)
    (h2_mul : ∀ (a b : F) (Q : G2), smul2 (a * b) Q = smul2 a (smul2 b Q))
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (e : G1 → G2 → GT)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (L : ℕ) (x r : F) (y m : ℕ → F) (σ1 : G1) (G2_gen : G2),
      let X2 := smul2 x G2_gen
      let Y2 := fun i => smul2 (y i) G2_gen
      let σ2 := smul1 (x + ∑ i ∈ Finset.range L, y i * m i) σ1
      let σ1' := smul1 r σ1
      let σ2' := smul1 r σ2
      e σ1 (X2 + ∑ i ∈ Finset.range L, smul2 (m i) (Y2 i)) = e σ2 G2_gen ∧
      e σ1' (X2 + ∑ i ∈ Finset.range L, smul2 (m i) (Y2 i)) = e σ2' G2_gen) ∧
    (∀ (L : ℕ) (x t u : F) (y m : ℕ → F) (G1_gen : G1) (G2_gen : G2),
      let X1 := smul1 x G1_gen
      let Y1 := fun i => smul1 (y i) G1_gen
      let X2 := smul2 x G2_gen
      let Y2 := fun i => smul2 (y i) G2_gen
      let C := smul1 t G1_gen + ∑ i ∈ Finset.range L, smul1 (m i) (Y1 i)
      let σ1 := smul1 u G1_gen
      let σ2_blind := smul1 u (X1 + C)
      let σ2 := σ2_blind - smul1 t σ1
      σ2 = smul1 (x + ∑ i ∈ Finset.range L, y i * m i) σ1 ∧
      e σ1 (X2 + ∑ i ∈ Finset.range L, smul2 (m i) (Y2 i)) = e σ2 G2_gen) ∧
    (∀ (L : ℕ) (x t_pres : F) (y m : ℕ → F) (discl : ℕ → Bool) (σ1 : G1) (G2_gen : G2),
      let X2 := smul2 x G2_gen
      let Y2 := fun i => smul2 (y i) G2_gen
      let σ2 := smul1 (x + ∑ i ∈ Finset.range L, y i * m i) σ1
      let σ2' := σ2 + smul1 t_pres σ1
      e σ1 (X2 + ∑ i ∈ Finset.range L, if discl i then smul2 (m i) (Y2 i) else 0) +
        smulT t_pres (e σ1 G2_gen) +
        (∑ i ∈ Finset.range L, if discl i then 0 else smulT (m i) (e σ1 (Y2 i))) =
      e σ2' G2_gen) := by
  have h1_zeroL : ∀ P : G1, smul1 0 P = 0 := fun P => by
    have h := h1_addL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul1 0 P) (by rw [add_zero]; exact h.symm)
  have h1_negL : ∀ (a : F) (P : G1), smul1 (-a) P = -smul1 a P := fun a P => by
    apply eq_neg_of_add_eq_zero_left
    rw [← h1_addL, neg_add_cancel, h1_zeroL]
  have h1_subL : ∀ (a b : F) (P : G1), smul1 (a - b) P = smul1 a P - smul1 b P := fun a b P => by
    rw [sub_eq_add_neg, h1_addL, h1_negL, ← sub_eq_add_neg]
  have h1_sumL : ∀ (M : ℕ) (c : ℕ → F) (P : G1),
      (∑ i ∈ Finset.range M, smul1 (c i) P) = smul1 (∑ i ∈ Finset.range M, c i) P := by
    intro M c P
    induction M with
    | zero => simp [h1_zeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← h1_addL]
  have h2_zeroL : ∀ Q : G2, smul2 0 Q = 0 := fun Q => by
    have h := h2_addL 0 0 Q; rw [add_zero] at h
    exact add_left_cancel (a := smul2 0 Q) (by rw [add_zero]; exact h.symm)
  have h2_sumL : ∀ (M : ℕ) (c : ℕ → F) (Q : G2),
      (∑ i ∈ Finset.range M, smul2 (c i) Q) = smul2 (∑ i ∈ Finset.range M, c i) Q := by
    intro M c Q
    induction M with
    | zero => simp [h2_zeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← h2_addL]
  have hT_zeroL : ∀ Z : GT, smulT 0 Z = 0 := fun Z => by
    have h := hT_addL 0 0 Z; rw [add_zero] at h
    exact add_left_cancel (a := smulT 0 Z) (by rw [add_zero]; exact h.symm)
  have hT_sumL : ∀ (M : ℕ) (c : ℕ → F) (Z : GT),
      (∑ i ∈ Finset.range M, smulT (c i) Z) = smulT (∑ i ∈ Finset.range M, c i) Z := by
    intro M c Z
    induction M with
    | zero => simp [hT_zeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← hT_addL]
  have hverify : ∀ (L : ℕ) (x : F) (y m : ℕ → F) (P : G1) (G2_gen : G2),
      e P (smul2 x G2_gen + ∑ i ∈ Finset.range L, smul2 (m i) (smul2 (y i) G2_gen)) =
      e (smul1 (x + ∑ i ∈ Finset.range L, y i * m i) P) G2_gen := by
    intro L x y m P G2_gen
    have hsum2 : (∑ i ∈ Finset.range L, smul2 (m i) (smul2 (y i) G2_gen)) =
        smul2 (∑ i ∈ Finset.range L, y i * m i) G2_gen := by
      rw [← h2_sumL]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← h2_mul, mul_comm]
    rw [hsum2, ← h2_addL]
    calc e P (smul2 (x + ∑ i ∈ Finset.range L, y i * m i) G2_gen)
        = smulT (x + ∑ i ∈ Finset.range L, y i * m i) (e P G2_gen) := he_smulR _ P G2_gen
      _ = e (smul1 (x + ∑ i ∈ Finset.range L, y i * m i) P) G2_gen := (he_smulL _ P G2_gen).symm
  refine ⟨?_, ?_, ?_⟩
  · intro L x r y m σ1 G2_gen X2 Y2 σ2 σ1' σ2'
    refine ⟨hverify L x y m σ1 G2_gen, ?_⟩
    have hσ2' : σ2' = smul1 (x + ∑ i ∈ Finset.range L, y i * m i) σ1' := by
      dsimp only [σ2', σ2, σ1']
      rw [← h1_mul, ← h1_mul, mul_comm r]
    rw [hσ2']
    exact hverify L x y m σ1' G2_gen
  · intro L x t u y m G1_gen G2_gen X1 Y1 X2 Y2 C σ1 σ2_blind σ2
    have hσ2 : σ2 = smul1 (x + ∑ i ∈ Finset.range L, y i * m i) σ1 := by
      dsimp only [σ2, σ2_blind, C, X1, Y1, σ1]
      have hsum1 : (∑ i ∈ Finset.range L, smul1 (m i) (smul1 (y i) G1_gen)) =
          smul1 (∑ i ∈ Finset.range L, y i * m i) G1_gen := by
        rw [← h1_sumL]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← h1_mul, mul_comm]
      rw [hsum1, ← h1_addL, ← h1_addL, ← h1_mul, ← h1_mul, ← h1_subL, ← h1_mul]
      congr 1; ring
    exact ⟨hσ2, by rw [hσ2]; exact hverify L x y m σ1 G2_gen⟩
  · intro L x t_pres y m discl σ1 G2_gen X2 Y2 σ2 σ2'
    have hdiscl : (∑ i ∈ Finset.range L, if discl i then smul2 (m i) (Y2 i) else 0) =
        smul2 (∑ i ∈ Finset.range L, if discl i then y i * m i else 0) G2_gen := by
      rw [← h2_sumL]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Y2]
      cases discl i <;> simp [h2_zeroL, ← h2_mul, mul_comm]
    have hhid : (∑ i ∈ Finset.range L, if discl i then 0 else smulT (m i) (e σ1 (Y2 i))) =
        smulT (∑ i ∈ Finset.range L, if discl i then 0 else y i * m i) (e σ1 G2_gen) := by
      rw [← hT_sumL]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Y2]
      cases discl i <;> simp [hT_zeroL, he_smulR, ← hT_mul, mul_comm]
    have hpart : (∑ i ∈ Finset.range L, if discl i then y i * m i else 0) +
        (∑ i ∈ Finset.range L, if discl i then 0 else y i * m i) =
        ∑ i ∈ Finset.range L, y i * m i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases discl i <;> simp
    have hσ2' : σ2' = smul1 ((x + ∑ i ∈ Finset.range L, y i * m i) + t_pres) σ1 := by
      dsimp only [σ2', σ2]
      rw [← h1_addL]
    dsimp only [X2]
    rw [hdiscl, hhid, ← h2_addL, he_smulR, ← hT_addL, ← hT_addL, hσ2', he_smulL]
    congr 1
    rw [← hpart]; ring

end B89G_1
