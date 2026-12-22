import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B119G_2

private lemma sum_range_comm {M : Type*} [AddCommMonoid M] (A B : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, f i j) =
    (∑ j ∈ Finset.range B, ∑ i ∈ Finset.range A, f i j) := by
  induction A with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, ih, Finset.sum_add_distrib]

/-- `Okamoto` (CRYPTO 1992) Generalized `k`-Base Witness-Indistinguishable Representation Signatures:
    Completeness, Kernel-Shift Witness Indistinguishability, 2-Transcript Extraction & Batching Theorem. -/
theorem okamoto_kbase_representation_sigs
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P))
    (hone : ∀ (P : Gp), smul 1 P = P) :
    (∀ (k : ℕ) (x r : ℕ → F) (c : F) (G : ℕ → Gp),
      let Y := ∑ i ∈ Finset.range k, smul (x i) (G i)
      let R := ∑ i ∈ Finset.range k, smul (r i) (G i)
      let z := fun i => r i + c * x i
      (∑ i ∈ Finset.range k, smul (z i) (G i)) = R + smul c Y) ∧
    (∀ (k : ℕ) (x r d : ℕ → F) (lam c : F) (G : ℕ → Gp),
      (∑ i ∈ Finset.range k, smul (d i) (G i)) = 0 →
      let x' := fun i => x i + lam * d i
      let r' := fun i => r i - c * lam * d i
      (∑ i ∈ Finset.range k, smul (x' i) (G i)) = (∑ i ∈ Finset.range k, smul (x i) (G i)) ∧
      (∑ i ∈ Finset.range k, smul (r' i) (G i)) = (∑ i ∈ Finset.range k, smul (r i) (G i)) ∧
      (∀ i, r' i + c * x' i = r i + c * x i)) ∧
    (∀ (k : ℕ) (x z1 z2 : ℕ → F) (c1 c2 c_inv : F) (G : ℕ → Gp) (R Y : Gp),
      Y = ∑ i ∈ Finset.range k, smul (x i) (G i) →
      (c1 - c2) * c_inv = 1 →
      (∑ i ∈ Finset.range k, smul (z1 i) (G i)) = R + smul c1 Y →
      (∑ i ∈ Finset.range k, smul (z2 i) (G i)) = R + smul c2 Y →
      let xhat := fun i => (z1 i - z2 i) * c_inv
      (∑ i ∈ Finset.range k, smul (xhat i) (G i)) = Y ∧
      (∑ i ∈ Finset.range k, smul (xhat i - x i) (G i)) = 0) ∧
    (∀ (N k : ℕ) (z : ℕ → ℕ → F) (c w : ℕ → F) (G : ℕ → Gp) (R Y : ℕ → Gp),
      (∀ j < N, (∑ i ∈ Finset.range k, smul (z j i) (G i)) = R j + smul (c j) (Y j)) →
      (∑ i ∈ Finset.range k, smul (∑ j ∈ Finset.range N, w j * z j i) (G i)) =
        (∑ j ∈ Finset.range N, smul (w j) (R j)) +
        ∑ j ∈ Finset.range N, smul (w j * c j) (Y j)) := by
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
  have hnegR : ∀ (a : F) (P : Gp), smul a (-P) = -smul a P := fun a P => by
    apply eq_neg_of_add_eq_zero_left; rw [← haddR, neg_add_cancel, hzeroR]
  have hsubR : ∀ (a : F) (P Q : Gp), smul a (P - Q) = smul a P - smul a Q := fun a P Q => by
    rw [sub_eq_add_neg, haddR, hnegR, ← sub_eq_add_neg]
  have hsumL : ∀ (K : ℕ) (f : ℕ → F) (P : Gp),
      (∑ i ∈ Finset.range K, smul (f i) P) = smul (∑ i ∈ Finset.range K, f i) P := by
    intro K f P
    induction K with
    | zero => simp [hzeroL]
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← haddL]
  have hsumR : ∀ (a : F) (K : ℕ) (g : ℕ → Gp),
      smul a (∑ i ∈ Finset.range K, g i) = ∑ i ∈ Finset.range K, smul a (g i) := by
    intro a K g
    induction K with
    | zero => simp [hzeroR]
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, haddR, ih]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k x r c G Y R z
    dsimp only [z, R, Y]
    rw [hsumR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [haddL, hmul]
  · intro k x r d lam c G hker x' r'
    refine ⟨?_, ?_, fun i => by dsimp only [x', r']; ring⟩
    · dsimp only [x']
      have h1 : (∑ i ∈ Finset.range k, smul (x i + lam * d i) (G i)) =
          (∑ i ∈ Finset.range k, smul (x i) (G i)) + smul lam (∑ i ∈ Finset.range k, smul (d i) (G i)) := by
        rw [hsumR, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [haddL, hmul]
      rw [h1, hker, hzeroR, add_zero]
    · dsimp only [r']
      have h1 : (∑ i ∈ Finset.range k, smul (r i - c * lam * d i) (G i)) =
          (∑ i ∈ Finset.range k, smul (r i) (G i)) - smul (c * lam) (∑ i ∈ Finset.range k, smul (d i) (G i)) := by
        rw [hsumR, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [hsubL, hmul]
      rw [h1, hker, hzeroR, sub_zero]
  · intro k x z1 z2 c1 c2 c_inv G R Y hY hcinv ht1 ht2 xhat
    have hdiff : (∑ i ∈ Finset.range k, smul (z1 i - z2 i) (G i)) = smul (c1 - c2) Y := by
      have hsub : (∑ i ∈ Finset.range k, smul (z1 i - z2 i) (G i)) =
          (∑ i ∈ Finset.range k, smul (z1 i) (G i)) - (∑ i ∈ Finset.range k, smul (z2 i) (G i)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => hsubL _ _ _
      rw [hsub, ht1, ht2, hsubL]; abel
    have hrec : (∑ i ∈ Finset.range k, smul (xhat i) (G i)) = Y := by
      have h1 : (∑ i ∈ Finset.range k, smul (xhat i) (G i)) =
          smul c_inv (∑ i ∈ Finset.range k, smul (z1 i - z2 i) (G i)) := by
        rw [hsumR]
        refine Finset.sum_congr rfl fun i _ => by dsimp only [xhat]; rw [← hmul, mul_comm c_inv]
      rw [h1, hdiff, ← hmul, mul_comm c_inv (c1 - c2), hcinv, hone]
    refine ⟨hrec, ?_⟩
    have hrel : (∑ i ∈ Finset.range k, smul (xhat i - x i) (G i)) =
        (∑ i ∈ Finset.range k, smul (xhat i) (G i)) - (∑ i ∈ Finset.range k, smul (x i) (G i)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hsubL _ _ _
    rw [hrel, hrec, ← hY, sub_self]
  · intro N k z c w G R Y hvalid
    have hL : (∑ i ∈ Finset.range k, smul (∑ j ∈ Finset.range N, w j * z j i) (G i)) =
        ∑ j ∈ Finset.range N, smul (w j) (∑ i ∈ Finset.range k, smul (z j i) (G i)) := by
      have h1 : (∑ i ∈ Finset.range k, smul (∑ j ∈ Finset.range N, w j * z j i) (G i)) =
          ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range N, smul (w j * z j i) (G i) :=
        Finset.sum_congr rfl fun i _ => (hsumL N (fun j => w j * z j i) (G i)).symm
      rw [h1, sum_range_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsumR]
      exact Finset.sum_congr rfl fun i _ => hmul (w j) (z j i) (G i)
    rw [hL, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hvalid j (Finset.mem_range.mp hj), haddR, ← hmul]

end B119G_2
