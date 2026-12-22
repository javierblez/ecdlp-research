import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B85G_2

/-- BBS+ Signatures, Unlinkable Randomized Presentation, Arbitrary-Subset Selective Disclosure &
    2-Transcript Fork Extraction Theorem (Au-Susilo-Mu / IETF CFRG `draft-irtf-cfrg-bbs-signatures`). -/
theorem bbs_plus_signatures_and_selective_disclosure_zk
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h1_addL : ∀ (a b : F) (P : G1), smul1 (a + b) P = smul1 a P + smul1 b P)
    (h1_addR : ∀ (a : F) (P Q : G1), smul1 a (P + Q) = smul1 a P + smul1 a Q)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (h1_one : ∀ (P : G1), smul1 1 P = P)
    (h2_addL : ∀ (a b : F) (Q : G2), smul2 (a + b) Q = smul2 a Q + smul2 b Q)
    (e : G1 → G2 → GT)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (L : ℕ) (sk e_sig s : F) (m : ℕ → F) (A P1 H0 : G1) (H : ℕ → G1) (P2 : G2),
      let B := P1 + smul1 s H0 + ∑ i ∈ Finset.range L, smul1 (m i) (H i)
      let W := smul2 sk P2
      smul1 (sk + e_sig) A = B →
      e A (W + smul2 e_sig P2) = e B P2) ∧
    (∀ (L : ℕ) (sk e_sig s r1 r2 r3 : F) (m : ℕ → F) (discl : ℕ → Bool)
        (A P1 H0 : G1) (H : ℕ → G1) (P2 : G2),
      let B := P1 + smul1 s H0 + ∑ i ∈ Finset.range L, smul1 (m i) (H i)
      let W := smul2 sk P2
      let A' := smul1 r1 A
      let A_bar := smul1 r1 B - smul1 e_sig A'
      let d := smul1 r1 B - smul1 r2 H0
      let s' := s - r2 * r3
      let C_discl := P1 + ∑ i ∈ Finset.range L, if discl i then smul1 (m i) (H i) else 0
      let C_hidden := ∑ i ∈ Finset.range L, if discl i then 0 else smul1 (-m i) (H i)
      smul1 (sk + e_sig) A = B → r3 * r1 = 1 →
      e A' W = e A_bar P2 ∧
      A_bar - d = smul1 (-e_sig) A' + smul1 r2 H0 ∧
      C_discl = smul1 r3 d + smul1 (-s') H0 + C_hidden) ∧
    (∀ (L : ℕ) (discl : ℕ → Bool) (A' A_bar d H0 C_discl T1 T2 : G1) (H : ℕ → G1)
        (c1 c2 dc_inv z_e1 z_e2 z_r21 z_r22 z_r31 z_r32 z_s1 z_s2 : F) (z_m1 z_m2 : ℕ → F),
      dc_inv * (c1 - c2) = 1 →
      smul1 z_e1 A' + smul1 z_r21 H0 = T1 + smul1 c1 (A_bar - d) →
      smul1 z_e2 A' + smul1 z_r22 H0 = T1 + smul1 c2 (A_bar - d) →
      smul1 z_r31 d + smul1 z_s1 H0 +
        (∑ i ∈ Finset.range L, if discl i then 0 else smul1 (z_m1 i) (H i)) = T2 + smul1 c1 C_discl →
      smul1 z_r32 d + smul1 z_s2 H0 +
        (∑ i ∈ Finset.range L, if discl i then 0 else smul1 (z_m2 i) (H i)) = T2 + smul1 c2 C_discl →
      let e_hat := -(dc_inv * (z_e1 - z_e2))
      let r2_hat := dc_inv * (z_r21 - z_r22)
      let r3_hat := dc_inv * (z_r31 - z_r32)
      let s_hat := -(dc_inv * (z_s1 - z_s2))
      let m_hat := fun i => -(dc_inv * (z_m1 i - z_m2 i))
      A_bar - d = smul1 (-e_hat) A' + smul1 r2_hat H0 ∧
      C_discl = smul1 r3_hat d + smul1 (-s_hat) H0 +
        ∑ i ∈ Finset.range L, if discl i then 0 else smul1 (-m_hat i) (H i)) := by
  have h1_zeroL : ∀ P : G1, smul1 0 P = 0 := fun P => by
    have h := h1_addL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul1 0 P) (by rw [add_zero]; exact h.symm)
  have h1_zeroR : ∀ a : F, smul1 a 0 = 0 := fun a => by
    have h := h1_addR a 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smul1 a 0) (by rw [add_zero]; exact h.symm)
  have h1_negL : ∀ (a : F) (P : G1), smul1 (-a) P = -smul1 a P := fun a P => by
    apply eq_neg_of_add_eq_zero_left
    rw [← h1_addL, neg_add_cancel, h1_zeroL]
  have h1_subL : ∀ (a b : F) (P : G1), smul1 (a - b) P = smul1 a P - smul1 b P := fun a b P => by
    rw [sub_eq_add_neg, h1_addL, h1_negL, ← sub_eq_add_neg]
  have h1_negR : ∀ (a : F) (P : G1), smul1 a (-P) = -smul1 a P := fun a P => by
    apply eq_neg_of_add_eq_zero_left
    rw [← h1_addR, neg_add_cancel, h1_zeroR]
  have h1_subR : ∀ (a : F) (P Q : G1), smul1 a (P - Q) = smul1 a P - smul1 a Q := fun a P Q => by
    rw [sub_eq_add_neg, h1_addR, h1_negR, ← sub_eq_add_neg]
  have h1_sumR : ∀ (M : ℕ) (a : F) (f : ℕ → G1),
      smul1 a (∑ i ∈ Finset.range M, f i) = ∑ i ∈ Finset.range M, smul1 a (f i) := by
    intro M a f
    induction M with
    | zero => simp [h1_zeroR]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, h1_addR, ih]
  refine ⟨?_, ?_, ?_⟩
  · intro L sk e_sig s m A P1 H0 H P2 B W hsig
    dsimp only [W]
    rw [← h2_addL, he_smulR, ← he_smulL, hsig]
  · intro L sk e_sig s r1 r2 r3 m discl A P1 H0 H P2 B W A' A_bar d s' C_discl C_hidden hsig hr31
    have hAbar_eq : A_bar = smul1 sk A' := by
      dsimp only [A_bar, A']
      rw [← hsig, ← h1_mul, ← h1_mul, ← h1_subL]
      have hsc : r1 * (sk + e_sig) - e_sig * r1 = sk * r1 := by ring
      rw [hsc, h1_mul]
    refine ⟨?_, ?_, ?_⟩
    · calc e A' W = e A' (smul2 sk P2) := rfl
        _ = smulT sk (e A' P2) := he_smulR sk A' P2
        _ = e (smul1 sk A') P2 := (he_smulL sk A' P2).symm
        _ = e A_bar P2 := by rw [hAbar_eq]
    · dsimp only [A_bar, d]
      rw [h1_negL]
      abel
    · have hd_sc : smul1 r3 d = B - smul1 (r2 * r3) H0 := by
        dsimp only [d]
        rw [h1_subR, ← h1_mul, hr31, h1_one, ← h1_mul, mul_comm r3 r2]
      have hs_sc : smul1 (-s') H0 = smul1 (r2 * r3) H0 - smul1 s H0 := by
        dsimp only [s']
        have hsc : -(s - r2 * r3) = r2 * r3 - s := by ring
        rw [hsc, h1_subL]
      have hpart : (∑ i ∈ Finset.range L, smul1 (m i) (H i)) + C_hidden =
          ∑ i ∈ Finset.range L, if discl i then smul1 (m i) (H i) else 0 := by
        dsimp only [C_hidden]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases discl i <;> simp [h1_negL]
      rw [hd_sc, hs_sc]
      dsimp only [C_discl, B]
      have hcancel :
          P1 + smul1 s H0 + (∑ i ∈ Finset.range L, smul1 (m i) (H i)) - smul1 (r2 * r3) H0 +
            (smul1 (r2 * r3) H0 - smul1 s H0) + C_hidden =
          P1 + ((∑ i ∈ Finset.range L, smul1 (m i) (H i)) + C_hidden) := by abel
      rw [hcancel, hpart]
  · intro L discl A' A_bar d H0 C_discl T1 T2 H c1 c2 dc_inv
      z_e1 z_e2 z_r21 z_r22 z_r31 z_r32 z_s1 z_s2 z_m1 z_m2
      hdc ht11 ht12 ht21 ht22 e_hat r2_hat r3_hat s_hat m_hat
    constructor
    · have hsub : smul1 (z_e1 - z_e2) A' + smul1 (z_r21 - z_r22) H0 = smul1 (c1 - c2) (A_bar - d) := by
        rw [h1_subL, h1_subL, h1_subL]
        have h1 : (smul1 z_e1 A' + smul1 z_r21 H0) - (smul1 z_e2 A' + smul1 z_r22 H0) =
            (T1 + smul1 c1 (A_bar - d)) - (T1 + smul1 c2 (A_bar - d)) := by rw [ht11, ht12]
        calc smul1 z_e1 A' - smul1 z_e2 A' + (smul1 z_r21 H0 - smul1 z_r22 H0)
            = (smul1 z_e1 A' + smul1 z_r21 H0) - (smul1 z_e2 A' + smul1 z_r22 H0) := by abel
          _ = (T1 + smul1 c1 (A_bar - d)) - (T1 + smul1 c2 (A_bar - d)) := h1
          _ = smul1 c1 (A_bar - d) - smul1 c2 (A_bar - d) := by abel
      have hsc := congrArg (smul1 dc_inv) hsub
      rw [h1_addR, ← h1_mul, ← h1_mul, ← h1_mul, hdc, h1_one] at hsc
      dsimp only [e_hat, r2_hat]
      rw [neg_neg]
      exact hsc.symm
    · have hsub : smul1 (z_r31 - z_r32) d + smul1 (z_s1 - z_s2) H0 +
          (∑ i ∈ Finset.range L, if discl i then 0 else smul1 (z_m1 i - z_m2 i) (H i)) =
          smul1 (c1 - c2) C_discl := by
        have hsum_sub :
            (∑ i ∈ Finset.range L, if discl i then 0 else smul1 (z_m1 i) (H i)) -
            (∑ i ∈ Finset.range L, if discl i then 0 else smul1 (z_m2 i) (H i)) =
            ∑ i ∈ Finset.range L, if discl i then 0 else smul1 (z_m1 i - z_m2 i) (H i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          cases discl i <;> simp [h1_subL]
        have h2 :
            (smul1 z_r31 d + smul1 z_s1 H0 +
              ∑ i ∈ Finset.range L, if discl i then 0 else smul1 (z_m1 i) (H i)) -
            (smul1 z_r32 d + smul1 z_s2 H0 +
              ∑ i ∈ Finset.range L, if discl i then 0 else smul1 (z_m2 i) (H i)) =
            (T2 + smul1 c1 C_discl) - (T2 + smul1 c2 C_discl) := by rw [ht21, ht22]
        rw [h1_subL, h1_subL, h1_subL, ← hsum_sub]
        calc smul1 z_r31 d - smul1 z_r32 d + (smul1 z_s1 H0 - smul1 z_s2 H0) +
              ((∑ i ∈ Finset.range L, if discl i then 0 else smul1 (z_m1 i) (H i)) -
               (∑ i ∈ Finset.range L, if discl i then 0 else smul1 (z_m2 i) (H i)))
            = (smul1 z_r31 d + smul1 z_s1 H0 +
                ∑ i ∈ Finset.range L, if discl i then 0 else smul1 (z_m1 i) (H i)) -
              (smul1 z_r32 d + smul1 z_s2 H0 +
                ∑ i ∈ Finset.range L, if discl i then 0 else smul1 (z_m2 i) (H i)) := by abel
          _ = (T2 + smul1 c1 C_discl) - (T2 + smul1 c2 C_discl) := h2
          _ = smul1 c1 C_discl - smul1 c2 C_discl := by abel
      have hsc := congrArg (smul1 dc_inv) hsub
      rw [h1_addR, h1_addR, h1_sumR, ← h1_mul, ← h1_mul, ← h1_mul, hdc, h1_one] at hsc
      dsimp only [r3_hat, s_hat, m_hat]
      rw [neg_neg]
      rw [← hsc]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      cases discl i <;> simp [h1_zeroR, h1_mul]

end B85G_2
