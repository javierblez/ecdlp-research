import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Basic
import Mathlib.Logic.Relation

namespace BandTotals

def overlaps {A : Type*} (lo hi : A → ℤ) (a b : A) : Prop :=
  ∃ z, lo a ≤ z ∧ z ≤ hi a ∧ lo b ≤ z ∧ z ≤ hi b

theorem interval_of_chain {A : Type*} (lo hi : A → ℤ) {a b : A}
    (path : Relation.ReflTransGen (overlaps lo hi) a b) {z : ℤ}
    (hl : lo a ≤ z) (hu : z ≤ hi b) : ∃ t, lo t ≤ z ∧ z ≤ hi t := by
  by_contra absent
  have below (t : A) (ht : lo t ≤ z) : hi t < z :=
    lt_of_not_ge (fun h => absent ⟨t, ht, h⟩)
  have hreach : lo b ≤ z := by
    clear hu
    induction path with
    | refl => exact hl
    | tail prior edge ih =>
      obtain ⟨v, _, hleft, hright, _⟩ := edge
      exact hright.trans (hleft.trans (below _ ih).le)
  exact absent ⟨b, hreach, hu⟩

/-- Every integral point between the sums of the row endpoints is a sum of row choices. -/
theorem box_totals {I : Type*} (s : Finset I) (lo hi : I → ℤ)
    (hv : ∀ i, lo i ≤ hi i) (z : ℤ) :
    (∃ f : I → ℤ, (∀ i ∈ s, lo i ≤ f i ∧ f i ≤ hi i) ∧ (∑ i ∈ s, f i) = z) ↔
      (∑ i ∈ s, lo i) ≤ z ∧ z ≤ ∑ i ∈ s, hi i := by
  classical
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨Finset.sum_le_sum (fun i h => (hf i h).1),
      Finset.sum_le_sum (fun i h => (hf i h).2)⟩
  · induction s using Finset.induction_on generalizing z with
    | empty =>
      rintro ⟨ha,hb⟩
      exact ⟨lo, by simp, by simpa using le_antisymm ha hb⟩
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rintro ⟨hl,hu⟩
      let v := max (lo a) (z-∑ i ∈ s, hi i)
      have hsum : (∑ i ∈ s, lo i) ≤ ∑ i ∈ s, hi i := Finset.sum_le_sum (fun i _ => hv i)
      have hvl : lo a ≤ v := le_max_left _ _
      have hvu : v ≤ hi a := max_le (hv a) (by omega)
      have hb : z-(∑ i ∈ s, hi i) ≤ v := le_max_right _ _
      have ht : v ≤ z-(∑ i ∈ s, lo i) := max_le (by omega) (by omega)
      obtain ⟨f,hf,hs⟩ := ih (z-v) ⟨by omega, by omega⟩
      let g (i : I) := if i = a then v else f i
      have hg (i : I) (hi' : i ∈ s) : g i = f i := by
        have hn : i ≠ a := fun e => ha (e ▸ hi')
        simp [g,hn]
      refine ⟨g, ?_, ?_⟩
      · intro i hi'
        rcases Finset.mem_insert.mp hi' with rfl | hs'
        · simpa only [g, ite_eq_left rfl] using And.intro hvl hvu
        · rw [hg i hs']
          exact hf i hs'
      · have ht' := Finset.sum_congr rfl hg
        simp only [g, ite_eq_left rfl] at ⊢
        change v + (∑ i ∈ s, g i) = z
        rw [ht',hs]
        omega

theorem union_endpoints {A : Type*} [Fintype A] [Nonempty A] (lo hi : A → ℤ)
    (hb : ∀ a, lo a ≤ hi a)
    (hc : ∀ a b, Relation.ReflTransGen (overlaps lo hi) a b) :
    ∃ a b, lo a ≤ hi b ∧ (∀ t, lo a ≤ lo t) ∧ (∀ t, hi t ≤ hi b) ∧
      ∀ z, (∃ t, lo t ≤ z ∧ z ≤ hi t) ↔ lo a ≤ z ∧ z ≤ hi b := by
  classical
  obtain ⟨a, _, hmin⟩ := Finset.exists_min_image Finset.univ lo Finset.univ_nonempty
  obtain ⟨b, _, hmax⟩ := Finset.exists_max_image Finset.univ hi Finset.univ_nonempty
  have hleft (t : A) := hmin t (Finset.mem_univ t)
  have hright (t : A) := hmax t (Finset.mem_univ t)
  refine ⟨a,b, (hb a).trans (hright a), hleft, hright, ?_⟩
  intro z
  constructor
  · rintro ⟨t,ht,hu⟩
    exact ⟨(hleft t).trans ht,hu.trans (hright t)⟩
  · rintro ⟨hl,hu⟩
    exact interval_of_chain lo hi (hc a b) hl hu

/-- A finite nonempty family of row boxes with overlap-connected total intervals.
The extremal assignments attain both endpoints and every intermediate integer is realized. -/
theorem connected_box_totals {A I : Type*} [Fintype A] [Nonempty A]
    (s : Finset I) (lo hi : A → I → ℤ) (hv : ∀ a i, lo a i ≤ hi a i)
    (hc : ∀ a b, Relation.ReflTransGen
      (overlaps (fun t => ∑ i ∈ s, lo t i) (fun t => ∑ i ∈ s, hi t i)) a b) :
    ∃ a b, let L := ∑ i ∈ s, lo a i
           let U := ∑ i ∈ s, hi b i
           L ≤ U ∧ (∀ t, L ≤ ∑ i ∈ s, lo t i) ∧ (∀ t, (∑ i ∈ s, hi t i) ≤ U) ∧
           ∀ z, (∃ t, ∃ f : I → ℤ, (∀ i ∈ s, lo t i ≤ f i ∧ f i ≤ hi t i) ∧
             (∑ i ∈ s, f i) = z) ↔ L ≤ z ∧ z ≤ U := by
  obtain ⟨a,b,hlu,hl,hu,h⟩ := union_endpoints _ _
    (fun t => Finset.sum_le_sum (fun i _ => hv t i)) hc
  refine ⟨a,b,hlu,hl,hu,?_⟩
  intro z
  simpa only [box_totals s _ _ (hv _) z] using h z

end BandTotals
