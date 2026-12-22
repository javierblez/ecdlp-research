import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace B60G_2

open Finset

def runMem {ι R : Type*} [DecidableEq ι] [CommRing R]
    (H : ι → R → ℕ → R) (T : ι → R) :
    (ι → ℕ) → List (ι × ℕ) → (ι → ℕ) × R × R
  | ts, [] => (ts, 1, 1)
  | ts, (a, t) :: rest =>
      let r_fac := H a (T a) (ts a)
      let w_fac := H a (T a) (t + 1)
      let ts' := Function.update ts a (t + 1)
      let (ts_end, pr, pw) := runMem H T ts' rest
      (ts_end, r_fac * pr, w_fac * pw)

private theorem mem_step_invariant {ι R : Type*} [DecidableEq ι] [CommRing R]
    (I : Finset ι) (H : ι → R → ℕ → R) (T : ι → R) (ts : ι → ℕ) (a : ι) (t : ℕ) (ha : a ∈ I) :
    (∏ i ∈ I, H i (T i) (ts i)) * H a (T a) (t + 1) =
    H a (T a) (ts a) * (∏ i ∈ I, H i (T i) (Function.update ts a (t + 1) i)) := by
  have h1 : ∏ i ∈ I, H i (T i) (ts i) = H a (T a) (ts a) * ∏ i ∈ I.erase a, H i (T i) (ts i) :=
    (mul_prod_erase I (fun i => H i (T i) (ts i)) ha).symm
  have h2 : ∏ i ∈ I, H i (T i) (Function.update ts a (t + 1) i) =
      H a (T a) (t + 1) * ∏ i ∈ I.erase a, H i (T i) (Function.update ts a (t + 1) i) := by
    have := (mul_prod_erase I (fun i => H i (T i) (Function.update ts a (t + 1) i)) ha).symm
    simpa [Function.update_self] using this
  have hrest : ∏ i ∈ I.erase a, H i (T i) (Function.update ts a (t + 1) i) =
      ∏ i ∈ I.erase a, H i (T i) (ts i) := by
    refine prod_congr rfl fun i hi => ?_
    have hne : i ≠ a := (mem_erase.mp hi).1
    rw [Function.update_of_ne hne]
  rw [h1, h2, hrest]; ring

/-- `Lasso` (Setty-Thaler-Wahby, EUROCRYPT 2024) Offline Memory-Checking Multiset Grand-Product
    Telescoping Invariant, Tampered-Read Detection & Decomposable-Table Spark Reduction. -/
theorem lasso_memory_checking_grand_product
    {ι ι1 ι2 ιJ R F : Type*} [DecidableEq ι] [CommRing R] [Field F]
    (I : Finset ι) (H : ι → R → ℕ → R) (T : ι → R) :
    (∀ (tr : List (ι × ℕ)) (ts : ι → ℕ), (∀ p ∈ tr, p.1 ∈ I) →
      let res := runMem H T ts tr
      (∏ i ∈ I, H i (T i) (ts i)) * res.2.2 = res.2.1 * (∏ i ∈ I, H i (T i) (res.1 i))) ∧
    (∀ (HF : ι → F → ℕ → F) (TF : ι → F) (ts : ι → ℕ) (a : ι) (t : ℕ) (v' : F),
      a ∈ I →
      HF a v' (ts a) ≠ HF a (TF a) (ts a) →
      (∏ i ∈ I, HF i (TF i) (Function.update ts a (t + 1) i)) ≠ 0 →
      (∏ i ∈ I, HF i (TF i) (ts i)) * HF a (TF a) (t + 1) ≠
        HF a v' (ts a) * (∏ i ∈ I, HF i (TF i) (Function.update ts a (t + 1) i))) ∧
    (∀ (J : Finset ιJ) (Tbig : ι1 × ι2 → R) (T1 : ι1 → R) (T2 : ι2 → R) (g : R → R → R),
      (∀ a1 a2, Tbig (a1, a2) = g (T1 a1) (T2 a2)) →
      ∀ (idx1 : ιJ → ι1) (idx2 : ιJ → ι2) (v1 v2 out r : ιJ → R),
        (∀ j ∈ J, v1 j = T1 (idx1 j) ∧ v2 j = T2 (idx2 j) ∧ out j = g (v1 j) (v2 j)) →
        (∀ j ∈ J, out j = Tbig (idx1 j, idx2 j)) ∧
        ∑ j ∈ J, r j * (out j - Tbig (idx1 j, idx2 j)) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro tr
    induction tr with
    | nil =>
        intro ts _
        simp [runMem]
    | cons hd tl ih =>
        rcases hd with ⟨a, t⟩
        intro ts hmem
        have ha : a ∈ I := hmem (a, t) (by simp)
        have htl : ∀ p ∈ tl, p.1 ∈ I := fun p hp => hmem p (by simp [hp])
        have hrec := ih (Function.update ts a (t + 1)) htl
        dsimp only [runMem]
        set res := runMem H T (Function.update ts a (t + 1)) tl
        dsimp only [res] at hrec
        have hstep := mem_step_invariant I H T ts a t ha
        calc (∏ i ∈ I, H i (T i) (ts i)) * (H a (T a) (t + 1) * res.2.2)
            = ((∏ i ∈ I, H i (T i) (ts i)) * H a (T a) (t + 1)) * res.2.2 := by ring
          _ = (H a (T a) (ts a) * ∏ i ∈ I, H i (T i) (Function.update ts a (t + 1) i)) * res.2.2 := by rw [hstep]
          _ = H a (T a) (ts a) * ((∏ i ∈ I, H i (T i) (Function.update ts a (t + 1) i)) * res.2.2) := by ring
          _ = H a (T a) (ts a) * (res.2.1 * ∏ i ∈ I, H i (T i) (res.1 i)) := by rw [hrec]
          _ = H a (T a) (ts a) * res.2.1 * ∏ i ∈ I, H i (T i) (res.1 i) := by ring
  · intro HF TF ts a t v' ha hne hprod_ne heq
    have hstep := mem_step_invariant I HF TF ts a t ha
    rw [hstep] at heq
    exact hne ((mul_right_cancel₀ hprod_ne heq).symm)
  · intro J Tbig T1 T2 g hdec idx1 idx2 v1 v2 out r hlook
    have hout : ∀ j ∈ J, out j = Tbig (idx1 j, idx2 j) := fun j hj => by
      obtain ⟨h1, h2, h3⟩ := hlook j hj
      rw [h3, h1, h2, hdec]
    refine ⟨hout, ?_⟩
    refine sum_eq_zero fun j hj => ?_
    rw [hout j hj, sub_self, mul_zero]

end B60G_2
