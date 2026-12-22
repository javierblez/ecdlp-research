import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B89G_2

/-- `Caulk+` / `Flookup` Subtable-Size Preprocessed KZG Lookup & Multi-Table Batched Pairing Theorem
    (Posen-Kattis, CCS 2022 / Gabizon-Khovratovich, ePrint 2022/1447). -/
theorem caulk_plus_flookup_subtable_kzg_lookup
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h1_addL : ∀ (a b : F) (P : G1), smul1 (a + b) P = smul1 a P + smul1 b P)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (h2_addL : ∀ (a b : F) (Q : G2), smul2 (a + b) Q = smul2 a Q + smul2 b Q)
    (h2_mul : ∀ (a b : F) (Q : G2), smul2 (a * b) Q = smul2 a (smul2 b Q))
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (e : G1 → G2 → GT)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (ZH ZI ZHI C CI QI ZV HV α : F) (G1_gen : G1) (G2_gen : G2),
      ZH = ZI * ZHI → C - CI = ZI * QI → ZI = ZV * HV →
      let cZH := smul1 ZH G1_gen
      let cZI := smul1 ZI G1_gen
      let cZHI := smul2 ZHI G2_gen
      let cC := smul1 C G1_gen
      let cCI := smul1 CI G1_gen
      let cQI := smul2 QI G2_gen
      let cZV := smul1 ZV G1_gen
      let cHV := smul2 HV G2_gen
      e cZI cZHI = e cZH G2_gen ∧
      e (cC - cCI) G2_gen = e cZI cQI ∧
      e cZI G2_gen = e cZV cHV ∧
      e ((cC - cCI) + smul1 α cZH) G2_gen = e cZI (cQI + smul2 α cZHI)) ∧
    (∀ (k : ℕ) (ZH α β : F) (ZI ZHI C CI QI : ℕ → F) (G1_gen : G1) (G2_gen : G2),
      (∀ i, i < k → ZH = ZI i * ZHI i) →
      (∀ i, i < k → C i - CI i = ZI i * QI i) →
      let cZH := smul1 ZH G1_gen
      let cZI := fun i => smul1 (ZI i) G1_gen
      let cZHI := fun i => smul2 (ZHI i) G2_gen
      let cC := fun i => smul1 (C i) G1_gen
      let cCI := fun i => smul1 (CI i) G1_gen
      let cQI := fun i => smul2 (QI i) G2_gen
      e (∑ i ∈ Finset.range k, smul1 (β ^ i) ((cC i - cCI i) + smul1 α cZH)) G2_gen =
        ∑ i ∈ Finset.range k, smulT (β ^ i) (e (cZI i) (cQI i + smul2 α (cZHI i)))) := by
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
  have hT_zeroL : ∀ Z : GT, smulT 0 Z = 0 := fun Z => by
    have h := hT_addL 0 0 Z; rw [add_zero] at h
    exact add_left_cancel (a := smulT 0 Z) (by rw [add_zero]; exact h.symm)
  have hT_sumL : ∀ (M : ℕ) (c : ℕ → F) (Z : GT),
      (∑ i ∈ Finset.range M, smulT (c i) Z) = smulT (∑ i ∈ Finset.range M, c i) Z := by
    intro M c Z
    induction M with
    | zero => simp [hT_zeroL]
    | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← hT_addL]
  have hpair_prod : ∀ (a b : F) (G1_gen : G1) (G2_gen : G2),
      e (smul1 a G1_gen) (smul2 b G2_gen) = smulT (a * b) (e G1_gen G2_gen) := by
    intro a b G1_gen G2_gen
    calc e (smul1 a G1_gen) (smul2 b G2_gen)
        = smulT a (e G1_gen (smul2 b G2_gen)) := he_smulL a G1_gen (smul2 b G2_gen)
      _ = smulT a (smulT b (e G1_gen G2_gen)) := by rw [he_smulR]
      _ = smulT (a * b) (e G1_gen G2_gen) := (hT_mul a b (e G1_gen G2_gen)).symm
  constructor
  · intro ZH ZI ZHI C CI QI ZV HV α G1_gen G2_gen hsub hval hlook
      cZH cZI cZHI cC cCI cQI cZV cHV
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [cZI, cZHI, cZH]
      rw [hpair_prod, he_smulL, hsub]
    · dsimp only [cC, cCI, cZI, cQI]
      rw [← h1_subL, he_smulL, hpair_prod, hval]
    · dsimp only [cZI, cZV, cHV]
      rw [he_smulL, hpair_prod, hlook]
    · dsimp only [cC, cCI, cZH, cZI, cQI, cZHI]
      rw [← h1_subL, ← h1_mul, ← h1_addL, ← h2_mul, ← h2_addL, he_smulL, hpair_prod]
      congr 1; rw [hval, hsub]; ring
  · intro k ZH α β ZI ZHI C CI QI G1_gen G2_gen hsub hval
      cZH cZI cZHI cC cCI cQI
    have hlhs : (∑ i ∈ Finset.range k, smul1 (β ^ i) ((cC i - cCI i) + smul1 α cZH)) =
        smul1 (∑ i ∈ Finset.range k, β ^ i * (ZI i * (QI i + α * ZHI i))) G1_gen := by
      rw [← h1_sumL]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik := Finset.mem_range.mp hi
      dsimp only [cC, cCI, cZH]
      rw [← h1_subL, ← h1_mul, ← h1_addL, ← h1_mul]
      congr 1; rw [hval i hik, hsub i hik]; ring
    have hrhs : (∑ i ∈ Finset.range k, smulT (β ^ i) (e (cZI i) (cQI i + smul2 α (cZHI i)))) =
        smulT (∑ i ∈ Finset.range k, β ^ i * (ZI i * (QI i + α * ZHI i))) (e G1_gen G2_gen) := by
      rw [← hT_sumL]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [cZI, cQI, cZHI]
      rw [← h2_mul, ← h2_addL, hpair_prod, ← hT_mul]
    rw [hlhs, hrhs, he_smulL]

end B89G_2
