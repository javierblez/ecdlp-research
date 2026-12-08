import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod

namespace PolynomialContact

open scoped BigOperators

variable {K : Type*} [Field K] {q : ℕ}

def pairs (q : ℕ) : Finset (Fin q × Fin q) :=
  let indices : Finset (Fin q) := Finset.univ
  (indices.product indices).filter fun ij => ij.1 < ij.2

private theorem pairs_size (q : ℕ) : (pairs q).card = q.choose 2 := by
  simpa [pairs] using (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin q))))

noncomputable def difference (P : Fin q → Polynomial K) (ij : Fin q × Fin q) : Polynomial K :=
  P ij.1 - P ij.2

noncomputable def contactProduct (P : Fin q → Polynomial K) : Polynomial K := (pairs q).prod (difference P)

noncomputable def totalContact (P : Fin q → Polynomial K) (a : K) : ℕ :=
  (pairs q).sum fun ij => Polynomial.rootMultiplicity a (difference P ij)

private theorem differences_nonzero (P : Fin q → Polynomial K) (hinj : Function.Injective P)
    (ij : Fin q × Fin q) (hij : ij ∈ pairs q) : difference P ij ≠ 0 := by
  have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
  exact sub_ne_zero.mpr (fun heq => (ne_of_lt hlt) (hinj heq))

theorem contactProduct_ne_zero (P : Fin q → Polynomial K) (hinj : Function.Injective P) :
    contactProduct P ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (differences_nonzero P hinj)

private theorem multiplicity_finset_prod {ι : Type*} (a : K) (f : ι → Polynomial K)
    (s : Finset ι) : (∀ i ∈ s, f i ≠ 0) →
    Polynomial.rootMultiplicity a (s.prod f) = s.sum (fun i => Polynomial.rootMultiplicity a (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simpa only [Finset.prod_empty, Finset.sum_empty, Polynomial.C_1] using
      (Polynomial.rootMultiplicity_C (1 : K) a)
  | @insert i s hi ih =>
    intro hn
    have hfactor : f i ≠ 0 := hn i (Finset.mem_insert_self i s)
    have hrest : ∀ j ∈ s, f j ≠ 0 := fun j hj => hn j (Finset.mem_insert_of_mem hj)
    have hprod : s.prod f ≠ 0 := Finset.prod_ne_zero_iff.mpr hrest
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hfactor hprod), ih hrest]

theorem contactProduct_multiplicity (P : Fin q → Polynomial K) (hinj : Function.Injective P)
    (a : K) : Polynomial.rootMultiplicity a (contactProduct P) = totalContact P a :=
  multiplicity_finset_prod a (difference P) (pairs q) (differences_nonzero P hinj)

private theorem product_degree_le (P : Fin q → Polynomial K) {d : ℕ}
    (hdeg : ∀ i, (P i).natDegree ≤ d) : (contactProduct P).natDegree ≤ d * q.choose 2 := by
  have hd (ij : Fin q × Fin q) : (difference P ij).natDegree ≤ d := by
    simpa only [difference, max_self] using
      Polynomial.natDegree_sub_le_of_le (hdeg ij.1) (hdeg ij.2)
  calc
    (contactProduct P).natDegree ≤ (pairs q).sum (fun ij => (difference P ij).natDegree) :=
      Polynomial.natDegree_prod_le (pairs q) (difference P)
    _ ≤ (pairs q).card * d := (pairs q).sum_le_card_nsmul _ _ (fun ij _ => hd ij)
    _ = d * q.choose 2 := by rw [pairs_size, Nat.mul_comm]

variable [Fintype K]

noncomputable def highContact (P : Fin q → Polynomial K) (h : ℕ) : Finset K := by
  classical
  exact Finset.univ.filter fun a => h ≤ totalContact P a

/-- Sum multiplicities on the threshold set, then over the entire field. -/
theorem highContact_card_mul (P : Fin q → Polynomial K) (hinj : Function.Injective P)
    {d h : ℕ} (hdeg : ∀ i, (P i).natDegree ≤ d) :
    (highContact P h).card * h ≤ d * q.choose 2 := by
  classical
  let G := contactProduct P
  let S := highContact P h
  have hpoint (a : K) (ha : a ∈ S) : h ≤ Polynomial.rootMultiplicity a G := by
    rw [show Polynomial.rootMultiplicity a G = totalContact P a from contactProduct_multiplicity P hinj a]
    exact (Finset.mem_filter.mp ha).2
  have hsum : (∑ a : K, Polynomial.rootMultiplicity a G) = G.roots.card := by
    simpa only [Polynomial.count_roots] using
      (Multiset.sum_count_eq_card (s := (Finset.univ : Finset K)) (m := G.roots)
        (fun a _ => Finset.mem_univ a))
  calc
    S.card * h ≤ S.sum (fun a => Polynomial.rootMultiplicity a G) :=
      S.card_nsmul_le_sum _ _ hpoint
    _ ≤ ∑ a : K, Polynomial.rootMultiplicity a G :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)
    _ = G.roots.card := hsum
    _ ≤ G.natDegree := Polynomial.card_roots' G
    _ ≤ d * q.choose 2 := product_degree_le P hdeg

theorem highContact_card_le_div (P : Fin q → Polynomial K) (hinj : Function.Injective P)
    {d h : ℕ} (hdeg : ∀ i, (P i).natDegree ≤ d) (hh : 0 < h) :
    (highContact P h).card ≤ d * q.choose 2 / h :=
  (Nat.le_div_iff_mul_le hh).mpr (highContact_card_mul P hinj hdeg)

end PolynomialContact
