import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Abel

namespace B17E_1

open Finset

private lemma fsum_smul {ι R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (S : Finset ι) (f : ι → R) (P : G) :
    (∑ i ∈ S, f i) • P = ∑ i ∈ S, f i • P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, add_smul, ih, sum_insert ha]

/-- Verification defect of a single RFC 8032 cofactored EdDSA signature `(Ri, Si, ki, Ai)`:
    vanishes iff `(h * Si) • B = h • Ri + (h * ki) • Ai`. -/
def eddsaDefect {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (B : G) (h : R) (Ri Ai : G) (Si ki : R) : G :=
  (h * Si) • B - h • Ri - (h * ki) • Ai

/-- Universal linear defect combination identity for RFC 8032 EdDSA randomized batch verification
    over ANY `Finset ι`: the batch defect equals `∑ i ∈ S, z i • eddsaDefect_i`. -/
theorem eddsa_batch_defect_eq_weighted_sum {ι R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (S : Finset ι) (B : G) (h : R)
    (Ri Ai : ι → G) (Si ki z : ι → R) :
    (∑ i ∈ S, z i * (h * Si i)) • B - (∑ i ∈ S, (z i * h) • Ri i) -
        (∑ i ∈ S, (z i * (h * ki i)) • Ai i) =
      ∑ i ∈ S, z i • eddsaDefect B h (Ri i) (Ai i) (Si i) (ki i) := by
  rw [fsum_smul, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold eddsaDefect
  rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]

/-- RFC 8032 EdDSA randomized batch completeness and single-forgery defect isolation:
    1. If every `i ∈ S` verifies (`eddsaDefect = 0`), the randomized batch equation holds identically.
    2. If all `i ∈ S` except `j ∈ S` verify, the batch equation defect is EXACTLY `z j • Δ_j`. -/
theorem eddsa_batch_completeness_and_isolation {ι R G : Type*} [DecidableEq ι]
    [CommRing R] [AddCommGroup G] [Module R G]
    (S : Finset ι) (B : G) (h : R)
    (Ri Ai : ι → G) (Si ki z : ι → R) :
    ((∀ i ∈ S, eddsaDefect B h (Ri i) (Ai i) (Si i) (ki i) = 0) →
      (∑ i ∈ S, z i * (h * Si i)) • B =
        (∑ i ∈ S, (z i * h) • Ri i) + (∑ i ∈ S, (z i * (h * ki i)) • Ai i)) ∧
    (∀ j ∈ S, (∀ i ∈ S, i ≠ j → eddsaDefect B h (Ri i) (Ai i) (Si i) (ki i) = 0) →
      (∑ i ∈ S, z i * (h * Si i)) • B - (∑ i ∈ S, (z i * h) • Ri i) -
          (∑ i ∈ S, (z i * (h * ki i)) • Ai i) =
        z j • eddsaDefect B h (Ri j) (Ai j) (Si j) (ki j)) := by
  constructor
  · intro hall
    have h0 := eddsa_batch_defect_eq_weighted_sum S B h Ri Ai Si ki z
    have hsum0 : ∑ i ∈ S, z i • eddsaDefect B h (Ri i) (Ai i) (Si i) (ki i) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rw [hall i hi, smul_zero]
    rw [hsum0] at h0
    have heq : (∑ i ∈ S, z i * (h * Si i)) • B -
        ((∑ i ∈ S, (z i * h) • Ri i) + (∑ i ∈ S, (z i * (h * ki i)) • Ai i)) = 0 := by
      calc (∑ i ∈ S, z i * (h * Si i)) • B -
            ((∑ i ∈ S, (z i * h) • Ri i) + (∑ i ∈ S, (z i * (h * ki i)) • Ai i))
          = (∑ i ∈ S, z i * (h * Si i)) • B - (∑ i ∈ S, (z i * h) • Ri i) -
              (∑ i ∈ S, (z i * (h * ki i)) • Ai i) := by abel
        _ = 0 := h0
    exact sub_eq_zero.mp heq
  · intro j hj hrest
    rw [eddsa_batch_defect_eq_weighted_sum]
    rw [← add_sum_erase _ _ hj]
    have herase : ∑ i ∈ S.erase j, z i • eddsaDefect B h (Ri i) (Ai i) (Si i) (ki i) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rw [hrest i (mem_of_mem_erase hi) (ne_of_mem_erase hi), smul_zero]
    rw [herase, add_zero]

end B17E_1
