import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.Defs

namespace B26F_1

open Finset

def frobTrace {G : Type*} [AddCommGroup G] (π : G →+ G) (k : ℕ) (Q : G) : G :=
  ∑ i ∈ range k, π^[i] Q

private lemma map_fsum {ι G : Type*} [AddCommGroup G] (f : G →+ G) (S : Finset ι) (g : ι → G) :
    f (∑ i ∈ S, g i) = ∑ i ∈ S, f (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, map_add, ih, sum_insert ha]

private lemma iter_hom_add {G : Type*} [AddCommGroup G] (π : G →+ G) (n : ℕ) (x y : G) :
    π^[n] (x + y) = π^[n] x + π^[n] y := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, map_add]

private lemma iter_hom_sub {G : Type*} [AddCommGroup G] (π : G →+ G) (n : ℕ) (x y : G) :
    π^[n] (x - y) = π^[n] x - π^[n] y := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, map_sub]

private lemma iter_hom_nsmul {G : Type*} [AddCommGroup G] (π : G →+ G) (n m : ℕ) (x : G) :
    π^[n] (m • x) = m • π^[n] x := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_nsmul]

private lemma iter_fixed {G : Type*} [AddCommGroup G] (π : G →+ G) (x : G)
    (hx : π x = x) (n : ℕ) : π^[n] x = x := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, hx]

private lemma nsmul_fsum {ι G : Type*} [AddCommGroup G] (m : ℕ) (S : Finset ι) (g : ι → G) :
    m • ∑ i ∈ S, g i = ∑ i ∈ S, m • g i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, nsmul_add, ih, sum_insert ha]

/-- Frobenius Trace-Map `Tr_k` Projector, Idempotency & Orthogonal `G_1 ⊕ G_2` Splitting Theorem
    over ANY `AddCommGroup G` and embedding degree `k : ℕ` with `π^[k] = id`. -/
theorem frob_trace_projector_and_g1_g2_splitting {G : Type*} [AddCommGroup G]
    (π : G →+ G) (k : ℕ) (hpk : ∀ Q, π^[k] Q = Q) (Q : G) :
    let TrQ := frobTrace π k Q
    let AQ := k • Q - TrQ
    (π TrQ = TrQ) ∧
    (frobTrace π k (π Q) = TrQ) ∧
    (frobTrace π k TrQ = k • TrQ) ∧
    (frobTrace π k AQ = 0 ∧ TrQ + AQ = k • Q) := by
  dsimp only
  have h1 : π (frobTrace π k Q) = frobTrace π k Q := by
    unfold frobTrace
    rw [map_fsum]
    cases k with
    | zero => simp
    | succ m =>
      have hl : ∑ i ∈ range (m + 1), π (π^[i] Q) = ∑ i ∈ range (m + 1), π^[i + 1] Q :=
        sum_congr rfl fun i _ => (Function.iterate_succ_apply' π i Q).symm
      rw [hl, sum_range_succ, sum_range_succ', hpk Q]
      rfl
  have h2 : frobTrace π k (π Q) = frobTrace π k Q := by
    unfold frobTrace
    have hl : ∑ i ∈ range k, π^[i] (π Q) = ∑ i ∈ range k, π (π^[i] Q) :=
      sum_congr rfl fun i _ => (Function.iterate_succ_apply π i Q).symm.trans (Function.iterate_succ_apply' π i Q)
    rw [hl, ← map_fsum]
    exact h1
  have h3 : frobTrace π k (frobTrace π k Q) = k • frobTrace π k Q := by
    unfold frobTrace
    calc ∑ i ∈ range k, π^[i] (frobTrace π k Q)
        = ∑ _i ∈ range k, frobTrace π k Q := sum_congr rfl fun i _ => iter_fixed π _ h1 i
      _ = k • frobTrace π k Q := by simp [card_range]
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · change ∑ i ∈ range k, π^[i] (k • Q - frobTrace π k Q) = 0
    have hsub : ∑ i ∈ range k, π^[i] (k • Q - frobTrace π k Q) =
        (∑ i ∈ range k, π^[i] (k • Q)) - ∑ i ∈ range k, π^[i] (frobTrace π k Q) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => iter_hom_sub π i _ _
    have hns : ∑ i ∈ range k, π^[i] (k • Q) = k • frobTrace π k Q := by
      calc ∑ i ∈ range k, π^[i] (k • Q)
          = ∑ i ∈ range k, k • π^[i] Q := sum_congr rfl fun i _ => iter_hom_nsmul π i k Q
        _ = k • ∑ i ∈ range k, π^[i] Q := (nsmul_fsum k (range k) _).symm
    rw [hsub, hns]
    change k • frobTrace π k Q - frobTrace π k (frobTrace π k Q) = 0
    rw [h3, sub_self]
  · exact add_sub_cancel _ _

end B26F_1
