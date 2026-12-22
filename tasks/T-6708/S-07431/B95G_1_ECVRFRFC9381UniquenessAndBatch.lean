import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B95G_1

/-- RFC 9381 `EC-VRF`: Verification Completeness, 2-Transcript Special Soundness (Output Uniqueness) &
    Randomized `m`-Proof Batch Verification Theorem. -/
theorem ec_vrf_rfc9381_uniqueness_and_batch
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P))
    (hone : ∀ (P : Gp), smul 1 P = P) :
    (∀ (sk k c : F) (G H : Gp),
      let Y := smul sk G
      let Γ := smul sk H
      let U := smul k G
      let V := smul k H
      let s := k + c * sk
      smul s G - smul c Y = U ∧ smul s H - smul c Γ = V) ∧
    (∀ (G H Y Γ U V : Gp) (c1 c2 dc_inv s1 s2 : F),
      dc_inv * (c1 - c2) = 1 →
      smul s1 G - smul c1 Y = U → smul s2 G - smul c2 Y = U →
      smul s1 H - smul c1 Γ = V → smul s2 H - smul c2 Γ = V →
      smul (dc_inv * (s1 - s2)) G = Y ∧ smul (dc_inv * (s1 - s2)) H = Γ) ∧
    (∀ (m : ℕ) (G : Gp) (Y H Γ U V : ℕ → Gp) (c s w r : ℕ → F),
      (∀ i, i < m → smul (s i) G - smul (c i) (Y i) = U i) →
      (∀ i, i < m → smul (s i) (H i) - smul (c i) (Γ i) = V i) →
      smul (∑ i ∈ Finset.range m, w i * s i) G =
        (∑ i ∈ Finset.range m, smul (w i) (U i)) + (∑ i ∈ Finset.range m, smul (w i * c i) (Y i)) ∧
      (∑ i ∈ Finset.range m, smul (r i * s i) (H i)) =
        (∑ i ∈ Finset.range m, smul (r i) (V i)) + (∑ i ∈ Finset.range m, smul (r i * c i) (Γ i))) := by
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
  have hextract : ∀ (B P W : Gp) (c1 c2 dc_inv s1 s2 : F),
      dc_inv * (c1 - c2) = 1 →
      smul s1 B - smul c1 P = W → smul s2 B - smul c2 P = W →
      smul (dc_inv * (s1 - s2)) B = P := by
    intro B P W c1 c2 dc_inv s1 s2 hdc h1 h2
    have hdiff : smul (s1 - s2) B = smul (c1 - c2) P := by
      rw [hsubL, hsubL]
      have h1' : smul s1 B = W + smul c1 P := eq_add_of_sub_eq h1
      have h2' : smul s2 B = W + smul c2 P := eq_add_of_sub_eq h2
      rw [h1', h2']; abel
    calc smul (dc_inv * (s1 - s2)) B
        = smul dc_inv (smul (s1 - s2) B) := hmul dc_inv (s1 - s2) B
      _ = smul dc_inv (smul (c1 - c2) P) := by rw [hdiff]
      _ = smul (dc_inv * (c1 - c2)) P := (hmul dc_inv (c1 - c2) P).symm
      _ = smul 1 P := by rw [hdc]
      _ = P := hone P
  refine ⟨?_, ?_, ?_⟩
  · intro sk k c G H Y Γ U V s
    dsimp only [Y, Γ, U, V, s]
    constructor
    · rw [haddL, hmul]; abel
    · rw [haddL, hmul]; abel
  · intro G H Y Γ U V c1 c2 dc_inv s1 s2 hdc hu1 hu2 hv1 hv2
    exact ⟨hextract G Y U c1 c2 dc_inv s1 s2 hdc hu1 hu2,
      hextract H Γ V c1 c2 dc_inv s1 s2 hdc hv1 hv2⟩
  · intro m G Y H Γ U V c s w r hU hV
    constructor
    · rw [← hsumL, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h1 : smul (s i) G = U i + smul (c i) (Y i) := eq_add_of_sub_eq (hU i (Finset.mem_range.mp hi))
      rw [hmul, h1, haddR, ← hmul]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h1 : smul (s i) (H i) = V i + smul (c i) (Γ i) := eq_add_of_sub_eq (hV i (Finset.mem_range.mp hi))
      rw [hmul, h1, haddR, ← hmul]

end B95G_1
