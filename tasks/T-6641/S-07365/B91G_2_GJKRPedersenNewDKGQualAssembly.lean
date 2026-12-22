import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B91G_2

def polyEval {F : Type*} [CommRing F] (t : ℕ) (c : ℕ → F) (x : F) : F :=
  ∑ k ∈ Finset.range t, c k * x ^ k

/-- `GJKR` Pedersen-DKG & New-DKG: Complaint-Filtered `QUAL` Aggregate Share Verification,
    Phase-2 Feldman Public-Key Assembly & Lagrange Threshold Reconstruction (EUROCRYPT 1999). -/
theorem gjkr_pedersen_new_dkg_qual_assembly
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P))
    (n t : ℕ) (ht : 0 < t) (a b : ℕ → ℕ → F) (qual : ℕ → Bool) (G H : Gp) :
    let C := fun i k => smul (a i k) G + smul (b i k) H
    let A := fun i k => smul (a i k) G
    let C_agg := fun k => ∑ i ∈ Finset.range n, if qual i then C i k else 0
    let A_agg := fun k => ∑ i ∈ Finset.range n, if qual i then A i k else 0
    let S := fun x => ∑ i ∈ Finset.range n, if qual i then polyEval t (a i) x else 0
    let S' := fun x => ∑ i ∈ Finset.range n, if qual i then polyEval t (b i) x else 0
    let sk := ∑ i ∈ Finset.range n, if qual i then a i 0 else 0
    let Y := ∑ i ∈ Finset.range n, if qual i then A i 0 else 0
    (∀ (i : ℕ) (x : F),
      smul (polyEval t (a i) x) G + smul (polyEval t (b i) x) H =
      ∑ k ∈ Finset.range t, smul (x ^ k) (C i k)) ∧
    (∀ x : F,
      smul (S x) G + smul (S' x) H = ∑ k ∈ Finset.range t, smul (x ^ k) (C_agg k)) ∧
    Y = smul sk G ∧
    (∀ x : F, smul (S x) G = ∑ k ∈ Finset.range t, smul (x ^ k) (A_agg k)) ∧
    (∀ (x_ev lam : ℕ → F),
      (∀ k, k < t → (∑ p ∈ Finset.range t, lam p * x_ev p ^ k) = if k = 0 then 1 else 0) →
      (∑ p ∈ Finset.range t, lam p * S (x_ev p)) = sk ∧
      (∑ p ∈ Finset.range t, smul (lam p) (smul (S (x_ev p)) G)) = Y) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hzeroR : ∀ c : F, smul c 0 = 0 := fun c => by
    have h := haddR c 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smul c 0) (by rw [add_zero]; exact h.symm)
  have hsumL : ∀ (M : ℕ) (c : ℕ → F) (P : Gp),
      (∑ i ∈ Finset.range M, smul (c i) P) = smul (∑ i ∈ Finset.range M, c i) P := by
    intro M c P
    induction M with
    | zero => simp [hzeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← haddL]
  have hsumR : ∀ (M : ℕ) (c : F) (f : ℕ → Gp),
      smul c (∑ i ∈ Finset.range M, f i) = ∑ i ∈ Finset.range M, smul c (f i) := by
    intro M c f
    induction M with
    | zero => simp [hzeroR]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, haddR, ih]
  have hsum_commF : ∀ (P Q : ℕ) (g : ℕ → ℕ → F),
      (∑ i ∈ Finset.range P, ∑ j ∈ Finset.range Q, g i j) =
      ∑ j ∈ Finset.range Q, ∑ i ∈ Finset.range P, g i j := by
    intro P Q g
    induction P with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range_succ]
  have hsum_commG : ∀ (P Q : ℕ) (g : ℕ → ℕ → Gp),
      (∑ i ∈ Finset.range P, ∑ j ∈ Finset.range Q, g i j) =
      ∑ j ∈ Finset.range Q, ∑ i ∈ Finset.range P, g i j := by
    intro P Q g
    induction P with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range_succ]
  intro C A C_agg A_agg S S' sk Y
  have hind : ∀ (i : ℕ) (x : F),
      smul (polyEval t (a i) x) G + smul (polyEval t (b i) x) H =
      ∑ k ∈ Finset.range t, smul (x ^ k) (C i k) := by
    intro i x
    unfold polyEval
    dsimp only [C]
    rw [← hsumL, ← hsumL, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [haddR, ← hmul, ← hmul, mul_comm (a i k), mul_comm (b i k)]
  have hY : Y = smul sk G := by
    dsimp only [Y, sk, A]
    rw [← hsumL]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases qual i <;> simp [hzeroL]
  refine ⟨hind, ?_, hY, ?_, ?_⟩
  · intro x
    dsimp only [S, S', C_agg]
    rw [← hsumL, ← hsumL, ← Finset.sum_add_distrib]
    have h1 : (∑ i ∈ Finset.range n,
        (smul (if qual i then polyEval t (a i) x else 0) G +
         smul (if qual i then polyEval t (b i) x else 0) H)) =
        ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range t, smul (x ^ k) (if qual i then C i k else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      cases qual i
      · simp [hzeroL, hzeroR]
      · simp only [↓reduceIte]
        exact hind i x
    rw [h1, hsum_commG]
    refine Finset.sum_congr rfl fun k _ => (hsumR n (x ^ k) _).symm
  · intro x
    dsimp only [S, A_agg, A]
    rw [← hsumL]
    have h1 : (∑ i ∈ Finset.range n, smul (if qual i then polyEval t (a i) x else 0) G) =
        ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range t, smul (x ^ k) (if qual i then smul (a i k) G else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      cases qual i
      · simp [hzeroL, hzeroR]
      · simp only [↓reduceIte]
        unfold polyEval
        rw [← hsumL]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hmul, mul_comm]
    rw [h1, hsum_commG]
    refine Finset.sum_congr rfl fun k _ => (hsumR n (x ^ k) _).symm
  · intro x_ev lam hlag
    have hpoly_rec : ∀ (c : ℕ → F),
        (∑ p ∈ Finset.range t, lam p * polyEval t c (x_ev p)) = c 0 := by
      intro c
      have h1 : (∑ p ∈ Finset.range t, lam p * polyEval t c (x_ev p)) =
          ∑ p ∈ Finset.range t, ∑ k ∈ Finset.range t, c k * (lam p * x_ev p ^ k) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        unfold polyEval
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, hsum_commF]
      have h2 : (∑ k ∈ Finset.range t, ∑ p ∈ Finset.range t, c k * (lam p * x_ev p ^ k)) =
          ∑ k ∈ Finset.range t, if k = 0 then c 0 else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← Finset.mul_sum, hlag k (Finset.mem_range.mp hk)]
        by_cases h0 : k = 0 <;> simp [h0]
      rw [h2]
      simp [Finset.sum_ite_eq', Finset.mem_range.mpr ht]
    have hsk_rec : (∑ p ∈ Finset.range t, lam p * S (x_ev p)) = sk := by
      dsimp only [S, sk]
      have h1 : (∑ p ∈ Finset.range t, lam p * ∑ i ∈ Finset.range n, if qual i then polyEval t (a i) (x_ev p) else 0) =
          ∑ p ∈ Finset.range t, ∑ i ∈ Finset.range n, if qual i then lam p * polyEval t (a i) (x_ev p) else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by cases qual i <;> simp
      rw [h1, hsum_commF]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases qual i
      · simp
      · simp only [↓reduceIte]
        exact hpoly_rec (a i)
    refine ⟨hsk_rec, ?_⟩
    have hG_rec : (∑ p ∈ Finset.range t, smul (lam p) (smul (S (x_ev p)) G)) =
        smul (∑ p ∈ Finset.range t, lam p * S (x_ev p)) G := by
      rw [← hsumL]
      refine Finset.sum_congr rfl fun p _ => (hmul (lam p) (S (x_ev p)) G).symm
    rw [hG_rec, hsk_rec, hY]

end B91G_2
