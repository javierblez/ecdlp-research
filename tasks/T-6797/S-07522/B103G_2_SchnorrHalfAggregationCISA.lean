import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B103G_2

/-- Non-Interactive Half-Aggregation of Schnorr Signatures (`CISA`, CRYPTO 2022):
    `n`-Signature Completeness, Incremental Tree Merging & 2-Transcript Single-Index Extraction Theorem. -/
theorem schnorr_half_aggregation_cisa
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P))
    (hone : ∀ (P : Gp), smul 1 P = P) :
    (∀ (n : ℕ) (G : Gp) (R PK : ℕ → Gp) (s e z : ℕ → F),
      (∀ i < n, smul (s i) G = R i + smul (e i) (PK i)) →
      smul (∑ i ∈ Finset.range n, z i * s i) G =
        (∑ i ∈ Finset.range n, smul (z i) (R i)) +
        (∑ i ∈ Finset.range n, smul (z i * e i) (PK i))) ∧
    (∀ (nA nB : ℕ) (G : Gp) (RA PKA RB PKB : ℕ → Gp) (eA zA eB zB : ℕ → F) (sA sB α β : F),
      smul sA G = (∑ i ∈ Finset.range nA, smul (zA i) (RA i)) +
                  (∑ i ∈ Finset.range nA, smul (zA i * eA i) (PKA i)) →
      smul sB G = (∑ i ∈ Finset.range nB, smul (zB i) (RB i)) +
                  (∑ i ∈ Finset.range nB, smul (zB i * eB i) (PKB i)) →
      smul (α * sA + β * sB) G =
        ((∑ i ∈ Finset.range nA, smul (α * zA i) (RA i)) +
         (∑ i ∈ Finset.range nB, smul (β * zB i) (RB i))) +
        ((∑ i ∈ Finset.range nA, smul ((α * zA i) * eA i) (PKA i)) +
         (∑ i ∈ Finset.range nB, smul ((β * zB i) * eB i) (PKB i)))) ∧
    (∀ (n j : ℕ) (G : Gp) (R PK : ℕ → Gp) (e z z' : ℕ → F) (s_agg s'_agg dz_inv : F),
      j < n →
      (∀ i < n, i ≠ j → z i = z' i) →
      dz_inv * (z j - z' j) = 1 →
      smul s_agg G = (∑ i ∈ Finset.range n, smul (z i) (R i)) +
                     (∑ i ∈ Finset.range n, smul (z i * e i) (PK i)) →
      smul s'_agg G = (∑ i ∈ Finset.range n, smul (z' i) (R i)) +
                      (∑ i ∈ Finset.range n, smul (z' i * e i) (PK i)) →
      smul (dz_inv * (s_agg - s'_agg)) G = R j + smul (e j) (PK j)) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hzeroR : ∀ a : F, smul a 0 = 0 := fun a => by
    have h := haddR a 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smul a 0) (by rw [add_zero]; exact h.symm)
  have hnegL : ∀ (a : F) (P : Gp), smul (-a) P = -smul a P := fun a P => by
    apply eq_neg_of_add_eq_zero_left; rw [← haddL, neg_add_cancel, hzeroL]
  have hsubL : ∀ (a b : F) (P : Gp), smul (a - b) P = smul a P - smul b P := fun a b P => by
    rw [sub_eq_add_neg, haddL, hnegL, ← sub_eq_add_neg]
  have hsumL : ∀ (M : ℕ) (f : ℕ → F) (P : Gp),
      (∑ i ∈ Finset.range M, smul (f i) P) = smul (∑ i ∈ Finset.range M, f i) P := by
    intro M f P
    induction M with
    | zero => simp [hzeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← haddL]
  have hsumR : ∀ (a : F) (M : ℕ) (g : ℕ → Gp),
      smul a (∑ i ∈ Finset.range M, g i) = ∑ i ∈ Finset.range M, smul a (g i) := by
    intro a M g
    induction M with
    | zero => simp [hzeroR]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, haddR, ih]
  refine ⟨?_, ?_, ?_⟩
  · intro n G R PK s e z hsig
    rw [← hsumL, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hmul, hsig i (Finset.mem_range.mp hi), haddR, ← hmul]
  · intro nA nB G RA PKA RB PKB eA zA eB zB sA sB α β hA hB
    rw [haddL, hmul, hmul, hA, hB, haddR, haddR, hsumR, hsumR, hsumR, hsumR]
    have hA1 : (∑ i ∈ Finset.range nA, smul α (smul (zA i) (RA i))) =
        ∑ i ∈ Finset.range nA, smul (α * zA i) (RA i) :=
      Finset.sum_congr rfl fun i _ => (hmul α (zA i) (RA i)).symm
    have hA2 : (∑ i ∈ Finset.range nA, smul α (smul (zA i * eA i) (PKA i))) =
        ∑ i ∈ Finset.range nA, smul ((α * zA i) * eA i) (PKA i) :=
      Finset.sum_congr rfl fun i _ => by rw [← hmul, mul_assoc]
    have hB1 : (∑ i ∈ Finset.range nB, smul β (smul (zB i) (RB i))) =
        ∑ i ∈ Finset.range nB, smul (β * zB i) (RB i) :=
      Finset.sum_congr rfl fun i _ => (hmul β (zB i) (RB i)).symm
    have hB2 : (∑ i ∈ Finset.range nB, smul β (smul (zB i * eB i) (PKB i))) =
        ∑ i ∈ Finset.range nB, smul ((β * zB i) * eB i) (PKB i) :=
      Finset.sum_congr rfl fun i _ => by rw [← hmul, mul_assoc]
    rw [hA1, hA2, hB1, hB2]
    abel
  · intro n j G R PK e z z' s_agg s'_agg dz_inv hj hagree hdz h1 h2
    have hj_mem : j ∈ Finset.range n := Finset.mem_range.mpr hj
    have hR_eq : (∑ i ∈ (Finset.range n).erase j, smul (z i) (R i)) =
        ∑ i ∈ (Finset.range n).erase j, smul (z' i) (R i) :=
      Finset.sum_congr rfl fun i hi => by
        have hmem := Finset.mem_erase.mp hi
        rw [hagree i (Finset.mem_range.mp hmem.2) hmem.1]
    have hPK_eq : (∑ i ∈ (Finset.range n).erase j, smul (z i * e i) (PK i)) =
        ∑ i ∈ (Finset.range n).erase j, smul (z' i * e i) (PK i) :=
      Finset.sum_congr rfl fun i hi => by
        have hmem := Finset.mem_erase.mp hi
        rw [hagree i (Finset.mem_range.mp hmem.2) hmem.1]
    have hdiff : smul (s_agg - s'_agg) G = smul (z j - z' j) (R j + smul (e j) (PK j)) := by
      rw [hsubL, h1, h2,
        ← Finset.add_sum_erase (Finset.range n) (fun i => smul (z i) (R i)) hj_mem,
        ← Finset.add_sum_erase (Finset.range n) (fun i => smul (z i * e i) (PK i)) hj_mem,
        ← Finset.add_sum_erase (Finset.range n) (fun i => smul (z' i) (R i)) hj_mem,
        ← Finset.add_sum_erase (Finset.range n) (fun i => smul (z' i * e i) (PK i)) hj_mem,
        hR_eq, hPK_eq, haddR, hsubL, ← hmul, sub_mul, hsubL]
      abel
    calc smul (dz_inv * (s_agg - s'_agg)) G
        = smul dz_inv (smul (s_agg - s'_agg) G) := hmul dz_inv (s_agg - s'_agg) G
      _ = smul dz_inv (smul (z j - z' j) (R j + smul (e j) (PK j))) := by rw [hdiff]
      _ = smul (dz_inv * (z j - z' j)) (R j + smul (e j) (PK j)) := (hmul dz_inv _ _).symm
      _ = smul 1 (R j + smul (e j) (PK j)) := by rw [hdz]
      _ = R j + smul (e j) (PK j) := hone _

end B103G_2
