import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Prod

namespace PolynomialCollisionBound

variable {K : Type*} [Field K] [Fintype K]

/-- Points at which two distinct polynomials in a fixed indexed family agree. -/
noncomputable def exceptional {q : ℕ} (polys : Fin q → Polynomial K) : Finset K := by
  classical
  exact Finset.univ.filter fun x =>
    ∃ i j, i < j ∧ polys i ≠ polys j ∧ (polys i).eval x = (polys j).eval x

/-- Each distinct pair contributes at most d points, where d bounds the individual degrees. -/
theorem exceptional_card_le {q d : ℕ} (polys : Fin q → Polynomial K)
    (hdegree : ∀ i, (polys i).natDegree ≤ d) :
    (exceptional polys).card ≤ d * q.choose 2 := by
  classical
  let indices : Finset (Fin q) := Finset.univ
  let pairs := (indices.product indices).filter fun pair => pair.1 < pair.2
  let roots (pair : Fin q × Fin q) := (Finset.univ : Finset K).filter fun x =>
    polys pair.1 ≠ polys pair.2 ∧ (polys pair.1).eval x = (polys pair.2).eval x
  have subset_union : exceptional polys ⊆ pairs.biUnion roots := by
    intro x hx
    obtain ⟨i, j, hij, hne, hval⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_biUnion.mpr ⟨(i, j), ?_, ?_⟩
    · simp [pairs, indices, hij]
    · simp [roots, hne, hval]
  have roots_card (pair : Fin q × Fin q) : (roots pair).card ≤ d := by
    have hsubset : (roots pair).val ⊆ (polys pair.1 - polys pair.2).roots := by
      intro x hx
      have hx' : x ∈ roots pair := hx
      obtain ⟨hne, hval⟩ := (Finset.mem_filter.mp hx').2
      refine Polynomial.mem_roots'.2 ⟨sub_ne_zero.mpr hne, ?_⟩
      change (polys pair.1 - polys pair.2).eval x = 0
      rw [Polynomial.eval_sub, hval, sub_self]
    exact (Polynomial.card_le_degree_of_subset_roots hsubset).trans (by
      simpa only [max_self] using
        Polynomial.natDegree_sub_le_of_le (hdegree pair.1) (hdegree pair.2))
  have pairs_card : pairs.card = q.choose 2 := by
    simpa [pairs, indices] using (Finset.card_product_filter_lt (s := indices))
  calc
    (exceptional polys).card ≤ (pairs.biUnion roots).card := Finset.card_le_card subset_union
    _ ≤ pairs.card * d := Finset.card_biUnion_le_card_mul pairs roots d (fun p _ => roots_card p)
    _ = d * q.choose 2 := by rw [pairs_card, Nat.mul_comm]

/-- Distinct constant polynomials have no point of agreement, including the zero polynomial. -/
theorem exceptional_eq_empty_of_degree_zero {q : ℕ} (polys : Fin q → Polynomial K)
    (hdegree : ∀ i, (polys i).natDegree = 0) : exceptional polys = ∅ := by
  apply Finset.card_eq_zero.mp
  have h := exceptional_card_le polys (fun i => (hdegree i).le)
  simpa using h

end PolynomialCollisionBound
