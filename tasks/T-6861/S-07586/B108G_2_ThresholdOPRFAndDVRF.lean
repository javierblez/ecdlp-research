import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B108G_2

/-- Threshold `2HashDH` `OPRF` (`JKK14`, EUROCRYPT 2014) & Distributed `VRF` (`DVRF`):
    Blind `t`-of-`n` Lagrange Unblinding, Batched `DLEQ` Aggregation & Subset-Invariance Theorem. -/
theorem threshold_oprf_and_dvrf
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P))
    (hone : ∀ (P : Gp), smul 1 P = P) :
    (∀ (S : Finset ℕ) (sk r r_inv : F) (ski lam : ℕ → F) (H : Gp),
      r_inv * r = 1 →
      (∑ i ∈ S, lam i * ski i) = sk →
      let B := smul r H
      let Z := fun i => smul (ski i) B
      smul r_inv (∑ i ∈ S, smul (lam i) (Z i)) = smul sk H) ∧
    (∀ (S : Finset ℕ) (c : F) (si lam : ℕ → F) (G B : Gp) (PK Z U V : ℕ → Gp),
      (∀ i ∈ S, smul (si i) G - smul c (PK i) = U i) →
      (∀ i ∈ S, smul (si i) B - smul c (Z i) = V i) →
      let s_agg := ∑ i ∈ S, lam i * si i
      smul s_agg G - smul c (∑ i ∈ S, smul (lam i) (PK i)) = ∑ i ∈ S, smul (lam i) (U i) ∧
      smul s_agg B - smul c (∑ i ∈ S, smul (lam i) (Z i)) = ∑ i ∈ S, smul (lam i) (V i)) ∧
    (∀ (S1 S2 : Finset ℕ) (sk : F) (ski lam1 lam2 : ℕ → F) (H : Gp),
      (∑ i ∈ S1, lam1 i * ski i) = sk →
      (∑ j ∈ S2, lam2 j * ski j) = sk →
      (∑ i ∈ S1, smul (lam1 i) (smul (ski i) H)) = (∑ j ∈ S2, smul (lam2 j) (smul (ski j) H)) ∧
      (∑ i ∈ S1, smul (lam1 i) (smul (ski i) H)) = smul sk H) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hzeroR : ∀ a : F, smul a 0 = 0 := fun a => by
    have h := haddR a 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smul a 0) (by rw [add_zero]; exact h.symm)
  have hnegR : ∀ (a : F) (P : Gp), smul a (-P) = -smul a P := fun a P => by
    apply eq_neg_of_add_eq_zero_left; rw [← haddR, neg_add_cancel, hzeroR]
  have hsubR : ∀ (a : F) (P Q : Gp), smul a (P - Q) = smul a P - smul a Q := fun a P Q => by
    rw [sub_eq_add_neg, haddR, hnegR, ← sub_eq_add_neg]
  have hsumL : ∀ (S : Finset ℕ) (f : ℕ → F) (P : Gp),
      (∑ i ∈ S, smul (f i) P) = smul (∑ i ∈ S, f i) P := by
    intro S f P
    induction S using Finset.induction_on with
    | empty => simp [hzeroL]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← haddL]
  have hsumR : ∀ (a : F) (S : Finset ℕ) (g : ℕ → Gp),
      smul a (∑ i ∈ S, g i) = ∑ i ∈ S, smul a (g i) := by
    intro a S g
    induction S using Finset.induction_on with
    | empty => simp [hzeroR]
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, haddR, ih]
  have hdleq_agg : ∀ (S : Finset ℕ) (c : F) (si lam : ℕ → F) (Base : Gp) (P W : ℕ → Gp),
      (∀ i ∈ S, smul (si i) Base - smul c (P i) = W i) →
      smul (∑ i ∈ S, lam i * si i) Base - smul c (∑ i ∈ S, smul (lam i) (P i)) =
        ∑ i ∈ S, smul (lam i) (W i) := by
    intro S c si lam Base P W hW
    rw [← hsumL, hsumR, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hmul, ← hmul c (lam i), mul_comm c (lam i), hmul (lam i) c, ← hsubR, hW i hi]
  refine ⟨?_, ?_, ?_⟩
  · intro S sk r r_inv ski lam H hr hlag B Z
    have hagg : (∑ i ∈ S, smul (lam i) (Z i)) = smul sk B := by
      have h1 : (∑ i ∈ S, smul (lam i) (Z i)) = ∑ i ∈ S, smul (lam i * ski i) B :=
        Finset.sum_congr rfl fun i _ => (hmul (lam i) (ski i) B).symm
      rw [h1, hsumL, hlag]
    rw [hagg]; dsimp only [B]
    rw [← hmul, ← hmul]
    have hsc : r_inv * sk * r = sk := by
      calc r_inv * sk * r = sk * (r_inv * r) := by ring
        _ = sk * 1 := by rw [hr]
        _ = sk := mul_one _
    rw [hsc]
  · intro S c si lam G B PK Z U V hU hV s_agg
    exact ⟨hdleq_agg S c si lam G PK U hU, hdleq_agg S c si lam B Z V hV⟩
  · intro S1 S2 sk ski lam1 lam2 H h1 h2
    have hL : (∑ i ∈ S1, smul (lam1 i) (smul (ski i) H)) = smul sk H := by
      have hm : (∑ i ∈ S1, smul (lam1 i) (smul (ski i) H)) = ∑ i ∈ S1, smul (lam1 i * ski i) H :=
        Finset.sum_congr rfl fun i _ => (hmul _ _ H).symm
      rw [hm, hsumL, h1]
    have hR : (∑ j ∈ S2, smul (lam2 j) (smul (ski j) H)) = smul sk H := by
      have hm : (∑ j ∈ S2, smul (lam2 j) (smul (ski j) H)) = ∑ j ∈ S2, smul (lam2 j * ski j) H :=
        Finset.sum_congr rfl fun j _ => (hmul _ _ H).symm
      rw [hm, hsumL, h2]
    exact ⟨hL.trans hR.symm, hL⟩

end B108G_2
