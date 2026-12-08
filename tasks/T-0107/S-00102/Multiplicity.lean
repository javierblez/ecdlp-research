import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Basic

namespace PolynomialMultiplicity

variable {K : Type*} [Field K] [Fintype K] {q : ℕ}

/-- Indices having the specified evaluation value at an input. -/
noncomputable def fiber (P : Fin q → Polynomial K) (x y : K) : Finset (Fin q) := by
  classical
  exact Finset.univ.filter fun i => (P i).eval x = y

/-- Inputs at which a value occurs at least k times. -/
noncomputable def crowded (P : Fin q → Polynomial K) (k : ℕ) : Finset K := by
  classical
  exact Finset.univ.filter fun x => ∃ y : K, k ≤ (fiber P x y).card

/-- Represent each unordered pair of different indices by its increasing ordering. -/
private def pairs (s : Finset (Fin q)) : Finset (Fin q × Fin q) :=
  (s.product s).filter fun ij => ij.1 < ij.2

private theorem mem_pairs {s : Finset (Fin q)} {ij : Fin q × Fin q} :
    ij ∈ pairs s ↔ ij.1 ∈ s ∧ ij.2 ∈ s ∧ ij.1 < ij.2 := by
  have hprod : ij ∈ s.product s ↔ ij.1 ∈ s ∧ ij.2 ∈ s := Finset.mem_product
  simp only [pairs, Finset.mem_filter, hprod, and_assoc]

private theorem pairs_card (s : Finset (Fin q)) : (pairs s).card = s.card.choose 2 :=
  Finset.card_product_filter_lt (s := s)

/-- Count incidences between inputs of multiplicity at least k and pairs of equal evaluations. -/
theorem multiplicity_bound {d k : ℕ} (P : Fin q → Polynomial K)
    (hinj : Function.Injective P) (hdegree : ∀ i, (P i).natDegree ≤ d) (_hk : 2 ≤ k) :
    (crowded P k).card * k.choose 2 ≤ d * q.choose 2 := by
  classical
  let S := crowded P k
  let T := pairs (Finset.univ : Finset (Fin q))
  let agrees (x : K) (ij : Fin q × Fin q) := (P ij.1).eval x = (P ij.2).eval x
  have hlower (x : K) (hx : x ∈ S) : k.choose 2 ≤ (T.bipartiteAbove agrees x).card := by
    obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hx).2
    have hsub : pairs (fiber P x y) ⊆ T.bipartiteAbove agrees x := by
      intro ij hij
      obtain ⟨hi, hj, hlt⟩ := mem_pairs.mp hij
      have hi' : (P ij.1).eval x = y := (Finset.mem_filter.mp hi).2
      have hj' : (P ij.2).eval x = y := (Finset.mem_filter.mp hj).2
      exact (Finset.mem_bipartiteAbove agrees).mpr
        ⟨mem_pairs.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hlt⟩, hi'.trans hj'.symm⟩
    calc
      k.choose 2 ≤ (fiber P x y).card.choose 2 := Nat.choose_le_choose 2 hy
      _ = (pairs (fiber P x y)).card := (pairs_card _).symm
      _ ≤ (T.bipartiteAbove agrees x).card := Finset.card_le_card hsub
  have hupper (ij : Fin q × Fin q) (hij : ij ∈ T) : (S.bipartiteBelow agrees ij).card ≤ d := by
    have hlt : ij.1 < ij.2 := (mem_pairs.mp hij).2.2
    have hne : P ij.1 ≠ P ij.2 := fun heq => (ne_of_lt hlt) (hinj heq)
    have hsub : (S.bipartiteBelow agrees ij).val ⊆ (P ij.1 - P ij.2).roots := by
      intro x hx
      have hx' : x ∈ S.bipartiteBelow agrees ij := hx
      have heval : (P ij.1).eval x = (P ij.2).eval x :=
        ((Finset.mem_bipartiteBelow agrees).mp hx').2
      refine Polynomial.mem_roots'.2 ⟨sub_ne_zero.mpr hne, ?_⟩
      change (P ij.1 - P ij.2).eval x = 0
      rw [Polynomial.eval_sub, heval, sub_self]
    exact (Polynomial.card_le_degree_of_subset_roots hsub).trans (by
      simpa only [max_self] using
        Polynomial.natDegree_sub_le_of_le (hdegree ij.1) (hdegree ij.2))
  have hsize : T.card = q.choose 2 := by
    simpa [T] using (pairs_card (Finset.univ : Finset (Fin q)))
  calc
    S.card * k.choose 2 ≤ T.card * d :=
      Finset.card_mul_le_card_mul agrees hlower hupper
    _ = d * q.choose 2 := by rw [hsize, Nat.mul_comm]

end PolynomialMultiplicity
