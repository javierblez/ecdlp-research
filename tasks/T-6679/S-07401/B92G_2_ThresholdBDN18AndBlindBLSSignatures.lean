import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B92G_2

/-- Threshold BLS (`Boldyreva`, PKC 2003), `BDN18` Rogue-Key-Immune Multi-Signatures (ASIACRYPT 2018),
    Randomized Distinct-Message Batch Verification & Blind-BLS Unblinding Theorem. -/
theorem threshold_bdn18_and_blind_bls_signatures
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h1_addL : ∀ (a b : F) (P : G1), smul1 (a + b) P = smul1 a P + smul1 b P)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (h1_one : ∀ (P : G1), smul1 1 P = P)
    (h2_addL : ∀ (a b : F) (Q : G2), smul2 (a + b) Q = smul2 a Q + smul2 b Q)
    (h2_mul : ∀ (a b : F) (Q : G2), smul2 (a * b) Q = smul2 a (smul2 b Q))
    (e : G1 → G2 → GT)
    (he_addL : ∀ (P1 P2 : G1) (Q : G2), e (P1 + P2) Q = e P1 Q + e P2 Q)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (t : ℕ) (sk : F) (s lam : ℕ → F) (H_m : G1) (G2_gen : G2),
      (∑ i ∈ Finset.range t, lam i * s i) = sk →
      let PK := smul2 sk G2_gen
      let PK_i := fun i => smul2 (s i) G2_gen
      let σ_i := fun i => smul1 (s i) H_m
      let σ := ∑ i ∈ Finset.range t, smul1 (lam i) (σ_i i)
      (∀ i, i < t → e (σ_i i) G2_gen = e H_m (PK_i i)) ∧
      σ = smul1 sk H_m ∧
      e σ G2_gen = e H_m PK) ∧
    (∀ (m : ℕ) (sk w r : ℕ → F) (H_m : G1) (H_msg : ℕ → G1) (G2_gen : G2),
      let PK_i := fun i => smul2 (sk i) G2_gen
      let σ_agg := ∑ i ∈ Finset.range m, smul1 (w i) (smul1 (sk i) H_m)
      let PK_agg := ∑ i ∈ Finset.range m, smul2 (w i) (PK_i i)
      let σ_batch := ∑ i ∈ Finset.range m, smul1 (r i) (smul1 (sk i) (H_msg i))
      e σ_agg G2_gen = e H_m PK_agg ∧
      e σ_batch G2_gen = ∑ i ∈ Finset.range m, smulT (r i) (e (H_msg i) (PK_i i))) ∧
    (∀ (sk b b_inv : F) (H_m : G1) (G2_gen : G2),
      b * b_inv = 1 →
      let PK := smul2 sk G2_gen
      let σ_blind := smul1 sk (smul1 b H_m)
      let σ := smul1 b_inv σ_blind
      σ = smul1 sk H_m ∧ e σ G2_gen = e H_m PK) := by
  have h1_zeroL : ∀ P : G1, smul1 0 P = 0 := fun P => by
    have h := h1_addL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul1 0 P) (by rw [add_zero]; exact h.symm)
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
  have he_zeroL : ∀ Q : G2, e 0 Q = 0 := fun Q => by
    have h := he_addL 0 0 Q; rw [add_zero] at h
    exact add_left_cancel (a := e 0 Q) (by rw [add_zero]; exact h.symm)
  have he_sumL : ∀ (M : ℕ) (f : ℕ → G1) (Q : G2),
      e (∑ i ∈ Finset.range M, f i) Q = ∑ i ∈ Finset.range M, e (f i) Q := by
    intro M f Q
    induction M with
    | zero => simp [he_zeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, he_addL, ih]
  have hbls : ∀ (c : F) (P : G1) (Q : G2), e (smul1 c P) Q = e P (smul2 c Q) := fun c P Q => by
    rw [he_smulL, he_smulR]
  refine ⟨?_, ?_, ?_⟩
  · intro t sk s lam H_m G2_gen hlag PK PK_i σ_i σ
    have hσ_eq : σ = smul1 sk H_m := by
      dsimp only [σ, σ_i]
      have h1 : (∑ i ∈ Finset.range t, smul1 (lam i) (smul1 (s i) H_m)) =
          ∑ i ∈ Finset.range t, smul1 (lam i * s i) H_m :=
        Finset.sum_congr rfl fun i _ => (h1_mul (lam i) (s i) H_m).symm
      rw [h1, h1_sumL, hlag]
    refine ⟨fun i _ => hbls (s i) H_m G2_gen, hσ_eq, ?_⟩
    rw [hσ_eq]; exact hbls sk H_m G2_gen
  · intro m sk w r H_m H_msg G2_gen PK_i σ_agg PK_agg σ_batch
    constructor
    · have h1 : σ_agg = smul1 (∑ i ∈ Finset.range m, w i * sk i) H_m := by
        dsimp only [σ_agg]
        rw [← h1_sumL]
        refine Finset.sum_congr rfl fun i _ => (h1_mul (w i) (sk i) H_m).symm
      have h2 : PK_agg = smul2 (∑ i ∈ Finset.range m, w i * sk i) G2_gen := by
        dsimp only [PK_agg, PK_i]
        rw [← h2_sumL]
        refine Finset.sum_congr rfl fun i _ => (h2_mul (w i) (sk i) G2_gen).symm
      rw [h1, h2]
      exact hbls _ H_m G2_gen
    · dsimp only [σ_batch, PK_i]
      rw [he_sumL]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [he_smulL, hbls (sk i) (H_msg i) G2_gen]
  · intro sk b b_inv H_m G2_gen hbb PK σ_blind σ
    have hσ : σ = smul1 sk H_m := by
      dsimp only [σ, σ_blind]
      rw [← h1_mul, ← h1_mul]
      have hsc : b_inv * sk * b = sk := by
        calc b_inv * sk * b = sk * (b * b_inv) := by ring
          _ = sk * 1 := by rw [hbb]
          _ = sk := mul_one sk
      rw [hsc]
    exact ⟨hσ, by rw [hσ]; exact hbls sk H_m G2_gen⟩

end B92G_2
