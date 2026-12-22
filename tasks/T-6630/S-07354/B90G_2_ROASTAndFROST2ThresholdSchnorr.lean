import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B90G_2

/-- `ROAST` / `FROST2` Asynchronous Robust `t`-of-`n` Threshold Schnorr: Identifiable-Abort Blame Attribution,
    Aggregate Completeness, Cross-Quorum Consistency & 2-Transcript Fork Extraction (CCS 2022 / RFC 9591). -/
theorem roast_and_frost2_threshold_schnorr
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P))
    (hone : ∀ (P : Gp), smul 1 P = P) :
    (∀ (t : ℕ) (sk c : F) (s lam d e_n rho : ℕ → F) (G : Gp),
      (∑ i ∈ Finset.range t, lam i * s i) = sk →
      let Y := smul sk G
      let Y_i := fun i => smul (s i) G
      let R_i := fun i => smul (d i) G + smul (rho i) (smul (e_n i) G)
      let R := ∑ i ∈ Finset.range t, R_i i
      let z_i := fun i => d i + rho i * e_n i + c * lam i * s i
      let z := ∑ i ∈ Finset.range t, z_i i
      (∀ i, i < t → smul (z_i i) G = R_i i + smul (c * lam i) (Y_i i)) ∧
      smul z G = R + smul c Y) ∧
    (∀ (t : ℕ) (sk : F) (s1 lam1 s2 lam2 : ℕ → F) (G : Gp),
      (∑ i ∈ Finset.range t, lam1 i * s1 i) = sk →
      (∑ i ∈ Finset.range t, lam2 i * s2 i) = sk →
      (∑ i ∈ Finset.range t, smul (lam1 i) (smul (s1 i) G)) =
      (∑ i ∈ Finset.range t, smul (lam2 i) (smul (s2 i) G))) ∧
    (∀ (R Y G : Gp) (c1 c2 dc_inv z1 z2 : F),
      dc_inv * (c1 - c2) = 1 →
      smul z1 G = R + smul c1 Y →
      smul z2 G = R + smul c2 Y →
      smul (dc_inv * (z1 - z2)) G = Y) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hnegL : ∀ (a : F) (P : Gp), smul (-a) P = -smul a P := fun a P => by
    apply eq_neg_of_add_eq_zero_left
    rw [← haddL, neg_add_cancel, hzeroL]
  have hsubL : ∀ (a b : F) (P : Gp), smul (a - b) P = smul a P - smul b P := fun a b P => by
    rw [sub_eq_add_neg, haddL, hnegL, ← sub_eq_add_neg]
  have hsumL : ∀ (M : ℕ) (f : ℕ → F) (P : Gp),
      (∑ i ∈ Finset.range M, smul (f i) P) = smul (∑ i ∈ Finset.range M, f i) P := by
    intro M f P
    induction M with
    | zero => simp [hzeroL]
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← haddL]
  refine ⟨?_, ?_, ?_⟩
  · intro t sk c s lam d e_n rho G hlag Y Y_i R_i R z_i z
    have hblame : ∀ i, i < t → smul (z_i i) G = R_i i + smul (c * lam i) (Y_i i) := by
      intro i _
      dsimp only [z_i, R_i, Y_i]
      rw [haddL, haddL, hmul, hmul]
    refine ⟨hblame, ?_⟩
    dsimp only [z]
    rw [← hsumL]
    have hagg : (∑ i ∈ Finset.range t, smul (z_i i) G) =
        (∑ i ∈ Finset.range t, R_i i) + (∑ i ∈ Finset.range t, smul (c * lam i) (Y_i i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => hblame i (Finset.mem_range.mp hi)
    rw [hagg]
    congr 1
    have hYsum : (∑ i ∈ Finset.range t, smul (c * lam i) (Y_i i)) =
        smul (c * ∑ i ∈ Finset.range t, lam i * s i) G := by
      rw [Finset.mul_sum, ← hsumL]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Y_i]
      rw [← hmul]; congr 1; ring
    rw [hYsum, hlag]
    dsimp only [Y]
    rw [hmul]
  · intro t sk s1 lam1 s2 lam2 G h1 h2
    have hq : ∀ (s lam : ℕ → F), (∑ i ∈ Finset.range t, lam i * s i) = sk →
        (∑ i ∈ Finset.range t, smul (lam i) (smul (s i) G)) = smul sk G := by
      intro s lam hlag
      have hr : (∑ i ∈ Finset.range t, smul (lam i) (smul (s i) G)) =
          ∑ i ∈ Finset.range t, smul (lam i * s i) G :=
        Finset.sum_congr rfl fun i _ => (hmul (lam i) (s i) G).symm
      rw [hr, hsumL, hlag]
    rw [hq s1 lam1 h1, hq s2 lam2 h2]
  · intro R Y G c1 c2 dc_inv z1 z2 hdc ht1 ht2
    have hdiff : smul (z1 - z2) G = smul (c1 - c2) Y := by
      rw [hsubL, hsubL, ht1, ht2]
      abel
    calc smul (dc_inv * (z1 - z2)) G
        = smul dc_inv (smul (z1 - z2) G) := hmul dc_inv (z1 - z2) G
      _ = smul dc_inv (smul (c1 - c2) Y) := by rw [hdiff]
      _ = smul (dc_inv * (c1 - c2)) Y := (hmul dc_inv (c1 - c2) Y).symm
      _ = smul 1 Y := by rw [hdc]
      _ = Y := hone Y

end B90G_2
