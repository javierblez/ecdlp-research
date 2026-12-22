import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B87G_1

/-- Shplonk / BDFG20 Multi-Set Disjoint-Point KZG Batch Opening & Single-Pairing Verification Theorem
    (Boneh-Drake-Fisch-Gabizon, EUROCRYPT 2020). -/
theorem shplonk_bdfg20_multiset_kzg_batch_opening
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h1_addL : ∀ (a b : F) (P : G1), smul1 (a + b) P = smul1 a P + smul1 b P)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (e : G1 → G2 → GT)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (k : ℕ) (γ ZT_x : F) (f_x r_x ZS_x Zdiff_x q_x : ℕ → F),
      (∀ i, i < k → f_x i - r_x i = ZS_x i * q_x i) →
      (∀ i, i < k → ZT_x = ZS_x i * Zdiff_x i) →
      let W_x := ∑ i ∈ Finset.range k, γ ^ i * q_x i
      (∑ i ∈ Finset.range k, γ ^ i * Zdiff_x i * (f_x i - r_x i)) = ZT_x * W_x ∧
      (∑ i ∈ Finset.range k, γ ^ i * Zdiff_x i * (f_x i - r_x i)) - ZT_x * W_x = 0) ∧
    (∀ (k : ℕ) (γ z τ ZT_z W_tau W'_tau : F) (f_tau r_z Zdiff_z : ℕ → F) (G1_gen : G1) (G2_gen : G2),
      let C := fun i => smul1 (f_tau i) G1_gen
      let W_comm := smul1 W_tau G1_gen
      let W'_comm := smul1 W'_tau G1_gen
      let G2_tau := smul2 τ G2_gen
      let L_tau := (∑ i ∈ Finset.range k, γ ^ i * Zdiff_z i * (f_tau i - r_z i)) - ZT_z * W_tau
      let F_comm :=
        (∑ i ∈ Finset.range k, smul1 (γ ^ i * Zdiff_z i) (C i)) -
        smul1 (∑ i ∈ Finset.range k, γ ^ i * Zdiff_z i * r_z i) G1_gen -
        smul1 ZT_z W_comm
      L_tau = (τ - z) * W'_tau →
      F_comm = smul1 L_tau G1_gen ∧
      e (F_comm + smul1 z W'_comm) G2_gen = e W'_comm G2_tau) := by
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
    | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← h1_addL]
  constructor
  · intro k γ ZT_x f_x r_x ZS_x Zdiff_x q_x hdiv hvan W_x
    have hfact : (∑ i ∈ Finset.range k, γ ^ i * Zdiff_x i * (f_x i - r_x i)) = ZT_x * W_x := by
      dsimp only [W_x]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik := Finset.mem_range.mp hi
      rw [hdiv i hik, hvan i hik]
      ring
    exact ⟨hfact, sub_eq_zero.mpr hfact⟩
  · intro k γ z τ ZT_z W_tau W'_tau f_tau r_z Zdiff_z G1_gen G2_gen
      C W_comm W'_comm G2_tau L_tau F_comm hquot
    have hF_eq : F_comm = smul1 L_tau G1_gen := by
      dsimp only [F_comm, C, W_comm, L_tau]
      have hterm1 : (∑ i ∈ Finset.range k, smul1 (γ ^ i * Zdiff_z i) (smul1 (f_tau i) G1_gen)) =
          smul1 (∑ i ∈ Finset.range k, γ ^ i * Zdiff_z i * f_tau i) G1_gen := by
        rw [← h1_sumL]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← h1_mul]
      rw [hterm1, ← h1_mul, ← h1_subL, ← h1_subL]
      congr 1
      have hdiff :
          (∑ i ∈ Finset.range k, γ ^ i * Zdiff_z i * f_tau i) -
          (∑ i ∈ Finset.range k, γ ^ i * Zdiff_z i * r_z i) =
          ∑ i ∈ Finset.range k, γ ^ i * Zdiff_z i * (f_tau i - r_z i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hdiff]
    refine ⟨hF_eq, ?_⟩
    have hlin : F_comm + smul1 z W'_comm = smul1 τ W'_comm := by
      rw [hF_eq, hquot]
      dsimp only [W'_comm]
      rw [← h1_mul, ← h1_mul, ← h1_addL]
      congr 1; ring
    rw [hlin]
    calc e (smul1 τ W'_comm) G2_gen = smulT τ (e W'_comm G2_gen) := he_smulL τ W'_comm G2_gen
      _ = e W'_comm (smul2 τ G2_gen) := (he_smulR τ W'_comm G2_gen).symm
      _ = e W'_comm G2_tau := rfl

end B87G_1
