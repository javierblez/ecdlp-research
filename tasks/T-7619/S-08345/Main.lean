import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# General Recursive Multivariate Semaev Summation Polynomials

This standalone Lean 4 + Mathlib formalization defines the general recursive multivariate
Semaev summation polynomial family `Semaev a b n = S_{n+3} ∈ R[x_0, ..., x_{n+2}]` for short
Weierstrass curves `y^2 = x^3 + a x + b` over an arbitrary commutative ring `R`, together
with the recursive common-root predicate `SemaevChain a b n`.

Main theorems (all kernel-checked with standard axioms only):
1. `Semaev_zero_eval`, `Semaev_zero_symm_01`, `Semaev_zero_symm_12`,
   `Semaev_zero_add_law_identity`, `Semaev_zero_eq_zero_of_add_law`:
   explicit base evaluation, symmetry, and short-Weierstrass addition-law algebraic identities for `S_3`.
2. `Semaev_degreeOf_le`: uniform per-variable degree bound `(Semaev a b n).degreeOf i ≤ 2 ^ (n + 1)`.
3. `Semaev_totalDegree_le`: uniform total-degree bound `(Semaev a b n).totalDegree ≤ (n + 2) * 2 ^ (n + 1)`.
4. `eval_Semaev_succ_eq_sylvMat_det`: compatibility of `MvPolynomial.eval` with the recursive
   `(2^(n+1) + 2) × (2^(n+1) + 2)` Sylvester resultant determinant.
5. `Semaev_eval_eq_zero_of_chain`: `SemaevChain a b n v → MvPolynomial.eval v (Semaev a b n) = 0`
   over any `[CommRing R]`, proved via Cramer's rule (`Matrix.adjugate_mul`) on the Vandermonde
   column vector `(1, z, ..., z^(d+1))`.
-/

namespace ECDLP.SemaevFamily

open MvPolynomial Matrix Finset

section BasicDegreeHelpers

variable {R σ τ : Type*} [CommRing R]

lemma degreeOf_neg_le (i : σ) (p : MvPolynomial σ R) : (-p).degreeOf i ≤ p.degreeOf i := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  apply Finset.sup_le
  intro s hs
  have hs' : s ∈ p.support := by
    rw [MvPolynomial.mem_support_iff] at hs ⊢
    simpa using hs
  exact Finset.le_sup (f := fun m : σ →₀ ℕ => m i) hs'

lemma degreeOf_sub_le (i : σ) (p q : MvPolynomial σ R) :
    (p - q).degreeOf i ≤ max (p.degreeOf i) (q.degreeOf i) := by
  rw [sub_eq_add_neg]
  calc
    (p + -q).degreeOf i ≤ max (p.degreeOf i) ((-q).degreeOf i) :=
      MvPolynomial.degreeOf_add_le i p (-q)
    _ ≤ max (p.degreeOf i) (q.degreeOf i) := max_le_max_left _ (degreeOf_neg_le i q)

lemma degreeOf_pow_le (i : σ) (p : MvPolynomial σ R) (k : ℕ) :
    (p ^ k).degreeOf i ≤ k * p.degreeOf i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    calc
      (p ^ k * p).degreeOf i ≤ (p ^ k).degreeOf i + p.degreeOf i :=
        MvPolynomial.degreeOf_mul_le i _ _
      _ ≤ k * p.degreeOf i + p.degreeOf i := Nat.add_le_add_right ih _

lemma degreeOf_monomial_le (i : σ) (u : σ →₀ ℕ) (r : R) :
    (MvPolynomial.monomial u r).degreeOf i ≤ u i := by
  rw [MvPolynomial.degreeOf_eq_sup]
  apply Finset.sup_le
  intro s hs
  have hs' : s = u := by
    have := MvPolynomial.support_monomial_subset hs
    simpa using this
  subst hs'
  exact le_rfl

lemma degreeOf_X_le_ite [DecidableEq σ] (i j : σ) :
    (MvPolynomial.X j : MvPolynomial σ R).degreeOf i ≤ if i = j then 1 else 0 := by
  rw [MvPolynomial.X]
  refine (degreeOf_monomial_le i (Finsupp.single j 1) (1 : R)).trans ?_
  by_cases h : i = j
  · subst h; simp
  · simp [h, Finsupp.single_eq_of_ne h]

lemma degreeOf_units_zsmul_le (i : σ) (u : ℤˣ) (p : MvPolynomial σ R) :
    (u • p).degreeOf i ≤ p.degreeOf i := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simpa [Units.smul_def] using degreeOf_neg_le i p

lemma degreeOf_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R)
    (i : σ) (B : ℕ) (hB : ∀ x ∈ s, (f x).degreeOf i ≤ B) :
    (∑ x ∈ s, f x).degreeOf i ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have haB : (f a).degreeOf i ≤ B := hB a (Finset.mem_insert_self a s)
    have hsB : (∑ x ∈ s, f x).degreeOf i ≤ B :=
      ih (fun x hx => hB x (Finset.mem_insert_of_mem hx))
    exact (MvPolynomial.degreeOf_add_le i _ _).trans (max_le haB hsB)

lemma degreeOf_finset_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) (i : σ) :
    (∏ x ∈ s, f x).degreeOf i ≤ ∑ x ∈ s, (f x).degreeOf i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add_left ih _)

lemma totalDegree_neg_le (p : MvPolynomial σ R) : (-p).totalDegree ≤ p.totalDegree := by
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro s hs
  have hs' : s ∈ p.support := by
    rw [MvPolynomial.mem_support_iff] at hs ⊢
    simpa using hs
  exact Finset.le_sup (f := fun m : σ →₀ ℕ => m.sum fun _ e => e) hs'

lemma totalDegree_sub_le (p q : MvPolynomial σ R) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  calc
    (p + -q).totalDegree ≤ max p.totalDegree (-q).totalDegree :=
      MvPolynomial.totalDegree_add p (-q)
    _ ≤ max p.totalDegree q.totalDegree := max_le_max_left _ (totalDegree_neg_le q)

lemma totalDegree_pow_le (p : MvPolynomial σ R) (k : ℕ) :
    (p ^ k).totalDegree ≤ k * p.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    calc
      (p ^ k * p).totalDegree ≤ (p ^ k).totalDegree + p.totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ k * p.totalDegree + p.totalDegree := Nat.add_le_add_right ih _

lemma totalDegree_monomial_le (u : σ →₀ ℕ) (r : R) :
    (MvPolynomial.monomial u r).totalDegree ≤ u.sum fun _ e => e := by
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro s hs
  have hs' : s = u := by
    have := MvPolynomial.support_monomial_subset hs
    simpa using this
  subst hs'
  exact le_rfl

lemma totalDegree_units_zsmul_le (u : ℤˣ) (p : MvPolynomial σ R) :
    (u • p).totalDegree ≤ p.totalDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simpa [Units.smul_def] using totalDegree_neg_le p

lemma totalDegree_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R)
    (B : ℕ) (hB : ∀ x ∈ s, (f x).totalDegree ≤ B) :
    (∑ x ∈ s, f x).totalDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have haB : (f a).totalDegree ≤ B := hB a (Finset.mem_insert_self a s)
    have hsB : (∑ x ∈ s, f x).totalDegree ≤ B :=
      ih (fun x hx => hB x (Finset.mem_insert_of_mem hx))
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le haB hsB)

lemma totalDegree_finset_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ x ∈ s, f x).totalDegree ≤ ∑ x ∈ s, (f x).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

lemma totalDegree_X_le' (i : σ) : (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  refine (totalDegree_monomial_le _ _).trans ?_
  simp

lemma degreeOf_rename_apply_le {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ R) (i : σ) :
    (MvPolynomial.rename f p).degreeOf (f i) ≤ p.degreeOf i := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply degreeOf_finset_sum_le
  intro u hu
  rw [MvPolynomial.rename_monomial]
  refine (degreeOf_monomial_le (f i) (Finsupp.mapDomain f u) (p.coeff u)).trans ?_
  have hmap : (Finsupp.mapDomain f u) (f i) = u i := by
    classical
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
    simp only [Finsupp.single_apply, hf.eq_iff]
    change (∑ a ∈ u.support, if a = i then u a else 0) = u i
    by_cases hi : i ∈ u.support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro a _ hai; simp [hai]
      · intro hnot; exact absurd hi hnot
    · rw [Finset.sum_eq_zero]
      · exact (Finsupp.notMem_support_iff.mp hi).symm
      · intro a ha
        have hai : a ≠ i := fun h => hi (h ▸ ha)
        simp [hai]
  rw [hmap, MvPolynomial.degreeOf_eq_sup]
  exact Finset.le_sup (f := fun m : σ →₀ ℕ => m i) hu

lemma degreeOf_rename_eq_zero_of_not_mem_range {f : σ → τ}
    (p : MvPolynomial σ R) {j : τ} (hj : j ∉ Set.range f) :
    (MvPolynomial.rename f p).degreeOf j = 0 := by
  apply Nat.eq_zero_of_le_zero
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply degreeOf_finset_sum_le
  intro u _
  rw [MvPolynomial.rename_monomial]
  refine (degreeOf_monomial_le j (Finsupp.mapDomain f u) (p.coeff u)).trans ?_
  rw [Finsupp.mapDomain_notin_range u j hj]

lemma totalDegree_rename_le' (f : σ → τ) (p : MvPolynomial σ R) :
    (MvPolynomial.rename f p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finset_sum_le
  intro u hu
  rw [MvPolynomial.rename_monomial]
  refine (totalDegree_monomial_le (Finsupp.mapDomain f u) (p.coeff u)).trans ?_
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
  unfold MvPolynomial.totalDegree
  exact Finset.le_sup (f := fun m : σ →₀ ℕ => m.sum fun _ e => e) hu

lemma degreeOf_det_le {n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R))
    (i : σ) (B : Fin n → ℕ) (hB : ∀ r c, (M r c).degreeOf i ≤ B r) :
    M.det.degreeOf i ≤ ∑ r : Fin n, B r := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  apply degreeOf_finset_sum_le
  intro π _
  refine (degreeOf_units_zsmul_le i _ _).trans ?_
  refine (degreeOf_finset_prod_le _ _ i).trans ?_
  apply Finset.sum_le_sum
  intro r _
  exact hB r (π r)

lemma totalDegree_det_le_of_shifted_bound {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R))
    (cap : Fin n → ℕ)
    (hcap : ∀ r c, M r c ≠ 0 → (M r c).totalDegree + c.val ≤ cap r + r.val) :
    M.det.totalDegree ≤ ∑ r : Fin n, cap r := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  apply totalDegree_finset_sum_le
  intro π _
  refine (totalDegree_units_zsmul_le _ _).trans ?_
  by_cases hzero : ∃ r : Fin n, M r (π r) = 0
  · rcases hzero with ⟨r, hr⟩
    have hprod : (∏ x : Fin n, M x (π x)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) hr
    simp [Matrix.transpose_apply, hprod]
  · push_neg at hzero
    refine (totalDegree_finset_prod_le _ _).trans ?_
    have hsum :
        (∑ r : Fin n, (M r (π r)).totalDegree) + (∑ r : Fin n, (π r).val) ≤
        (∑ r : Fin n, cap r) + (∑ r : Fin n, r.val) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro r _
      exact hcap r (π r) (hzero r)
    have hperm : (∑ r : Fin n, (π r).val) = ∑ r : Fin n, r.val :=
      Equiv.sum_comp π (fun x : Fin n => x.val)
    rw [hperm] at hsum
    exact Nat.le_of_add_le_add_right hsum

end BasicDegreeHelpers

section LastVariableExtraction

variable {R : Type*} [CommRing R]

/-- Append an exponent `k` for the last variable `Fin.last m` to a monomial on `Fin m`. -/
noncomputable def snocFinsupp {m : ℕ} (s : Fin m →₀ ℕ) (k : ℕ) : Fin (m + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.snoc s k)

/-- Restrict a monomial on `Fin (m + 1)` to its first `m` variables. -/
noncomputable def initFinsupp {m : ℕ} (u : Fin (m + 1) →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin m => u i.castSucc)

@[simp] lemma snocFinsupp_castSucc {m : ℕ} (s : Fin m →₀ ℕ) (k : ℕ) (i : Fin m) :
    snocFinsupp s k i.castSucc = s i := by
  simp [snocFinsupp]

@[simp] lemma snocFinsupp_last {m : ℕ} (s : Fin m →₀ ℕ) (k : ℕ) :
    snocFinsupp s k (Fin.last m) = k := by
  simp [snocFinsupp]

@[simp] lemma initFinsupp_apply {m : ℕ} (u : Fin (m + 1) →₀ ℕ) (i : Fin m) :
    initFinsupp u i = u i.castSucc := by
  simp [initFinsupp]

lemma snocFinsupp_initFinsupp {m : ℕ} (u : Fin (m + 1) →₀ ℕ) :
    snocFinsupp (initFinsupp u) (u (Fin.last m)) = u := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp
  · intro i; simp

lemma initFinsupp_snocFinsupp {m : ℕ} (s : Fin m →₀ ℕ) (k : ℕ) :
    initFinsupp (snocFinsupp s k) = s := by
  ext i
  simp

lemma snocFinsupp_eq_iff {m : ℕ} (s : Fin m →₀ ℕ) (k : ℕ) (u : Fin (m + 1) →₀ ℕ) :
    snocFinsupp s k = u ↔ initFinsupp u = s ∧ u (Fin.last m) = k := by
  constructor
  · rintro rfl
    exact ⟨initFinsupp_snocFinsupp s k, snocFinsupp_last s k⟩
  · rintro ⟨rfl, rfl⟩
    exact snocFinsupp_initFinsupp u

lemma snocFinsupp_sum {m : ℕ} (s : Fin m →₀ ℕ) (k : ℕ) :
    ((snocFinsupp s k).sum fun _ e => e) = (s.sum fun _ e => e) + k := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
    Fin.sum_univ_castSucc]
  simp

/-- View `P ∈ R[x_0, ..., x_m]` as a univariate polynomial in its last variable `x_m` with
coefficients in `R[x_0, ..., x_{m-1}]`. -/
noncomputable def toPolyLast (m : ℕ) :
    MvPolynomial (Fin (m + 1)) R →+* Polynomial (MvPolynomial (Fin m) R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (fun i =>
    if h : i.val < m then Polynomial.C (MvPolynomial.X ⟨i.val, h⟩) else Polynomial.X)

lemma toPolyLast_C (m : ℕ) (r : R) :
    toPolyLast (R := R) m (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
  simp [toPolyLast]

lemma toPolyLast_X_castSucc (m : ℕ) (i : Fin m) :
    toPolyLast (R := R) m (MvPolynomial.X i.castSucc) = Polynomial.C (MvPolynomial.X i) := by
  simp [toPolyLast, i.isLt]

lemma toPolyLast_X_last (m : ℕ) :
    toPolyLast (R := R) m (MvPolynomial.X (Fin.last m)) = Polynomial.X := by
  simp [toPolyLast]

lemma toPolyLast_monomial (m : ℕ) (u : Fin (m + 1) →₀ ℕ) (r : R) :
    toPolyLast (R := R) m (MvPolynomial.monomial u r) =
      Polynomial.monomial (u (Fin.last m)) (MvPolynomial.monomial (initFinsupp u) r) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_castSucc, ← mul_assoc, map_mul, map_mul, map_prod, map_pow,
    toPolyLast_C, toPolyLast_X_last]
  have hprod :
      (∏ i : Fin m, toPolyLast (R := R) m (MvPolynomial.X i.castSucc ^ u i.castSucc)) =
        Polynomial.C (∏ i : Fin m, MvPolynomial.X i ^ initFinsupp u i) := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_pow, toPolyLast_X_castSucc, map_pow, initFinsupp_apply]
  rw [hprod, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

lemma poly_coeff_finset_sum {ι A : Type*} [Semiring A] (s : Finset ι)
    (f : ι → Polynomial A) (k : ℕ) :
    (∑ x ∈ s, f x).coeff k = ∑ x ∈ s, (f x).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

lemma coeff_toPolyLast_coeff (m : ℕ) (P : MvPolynomial (Fin (m + 1)) R)
    (k : ℕ) (s : Fin m →₀ ℕ) :
    ((toPolyLast (R := R) m P).coeff k).coeff s = P.coeff (snocFinsupp s k) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, poly_coeff_finset_sum, MvPolynomial.coeff_sum]
  have hterm :
      ∀ u ∈ P.support,
        ((toPolyLast (R := R) m (MvPolynomial.monomial u (P.coeff u))).coeff k).coeff s =
          if u = snocFinsupp s k then P.coeff u else 0 := by
    intro u _
    by_cases hk : u (Fin.last m) = k
    · by_cases hs : initFinsupp u = s
      · have hu : u = snocFinsupp s k := ((snocFinsupp_eq_iff s k u).2 ⟨hs, hk⟩).symm
        subst hu
        simp [toPolyLast_monomial, initFinsupp_snocFinsupp, Polynomial.coeff_monomial,
          MvPolynomial.coeff_monomial]
      · have hu : u ≠ snocFinsupp s k := fun h => hs ((snocFinsupp_eq_iff s k u).1 h.symm).1
        have hs' : s ≠ initFinsupp u := Ne.symm hs
        simp [toPolyLast_monomial, Polynomial.coeff_monomial, MvPolynomial.coeff_monomial,
          hk, hs, hs', hu]
    · have hu : u ≠ snocFinsupp s k := fun h => hk ((snocFinsupp_eq_iff s k u).1 h.symm).2
      have hk' : k ≠ u (Fin.last m) := Ne.symm hk
      simp [toPolyLast_monomial, Polynomial.coeff_monomial, hk, hk', hu]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : snocFinsupp s k ∈ P.support
  · rw [Finset.sum_eq_single (snocFinsupp s k)]
    · simp
    · intro u _ hu; simp [hu]
    · intro hnot; exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
    · intro u hu
      have hne : u ≠ snocFinsupp s k := fun h => hmem (h ▸ hu)
      simp [hne]

lemma toPolyLast_coeff_eq_zero_of_gt_degreeOf (m : ℕ) (P : MvPolynomial (Fin (m + 1)) R)
    {k : ℕ} (hk : P.degreeOf (Fin.last m) < k) :
    (toPolyLast (R := R) m P).coeff k = 0 := by
  ext s
  rw [coeff_toPolyLast_coeff, MvPolynomial.coeff_zero]
  by_contra hne
  have hmem : snocFinsupp s k ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : (snocFinsupp s k) (Fin.last m) ≤ P.degreeOf (Fin.last m) := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun u : Fin (m + 1) →₀ ℕ => u (Fin.last m)) hmem
  rw [snocFinsupp_last] at hle
  omega

lemma toPolyLast_natDegree_le_degreeOf (m : ℕ) (P : MvPolynomial (Fin (m + 1)) R) :
    (toPolyLast (R := R) m P).natDegree ≤ P.degreeOf (Fin.last m) := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  exact toPolyLast_coeff_eq_zero_of_gt_degreeOf m P hk

lemma degreeOf_toPolyLast_coeff_le (m : ℕ) (P : MvPolynomial (Fin (m + 1)) R)
    (k : ℕ) (i : Fin m) :
    ((toPolyLast (R := R) m P).coeff k).degreeOf i ≤ P.degreeOf i.castSucc := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  apply Finset.sup_le
  intro s hs
  rw [MvPolynomial.mem_support_iff, coeff_toPolyLast_coeff] at hs
  have hmem : snocFinsupp s k ∈ P.support := MvPolynomial.mem_support_iff.mpr hs
  have hle := Finset.le_sup (f := fun u : Fin (m + 1) →₀ ℕ => u i.castSucc) hmem
  simpa using hle

lemma totalDegree_toPolyLast_coeff_add_le (m : ℕ) (P : MvPolynomial (Fin (m + 1)) R)
    (k : ℕ) (hne : (toPolyLast (R := R) m P).coeff k ≠ 0) :
    ((toPolyLast (R := R) m P).coeff k).totalDegree + k ≤ P.totalDegree := by
  have hnonempty : ((toPolyLast (R := R) m P).coeff k).support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
  rcases Finset.exists_mem_eq_sup _ hnonempty (fun s : Fin m →₀ ℕ => s.sum fun _ e => e) with
    ⟨s, hs, hsup⟩
  change (((toPolyLast (R := R) m P).coeff k).support.sup fun t => t.sum fun _ e => e) + k ≤ _
  rw [hsup]
  rw [MvPolynomial.mem_support_iff, coeff_toPolyLast_coeff] at hs
  have hmem : snocFinsupp s k ∈ P.support := MvPolynomial.mem_support_iff.mpr hs
  have hle := Finset.le_sup (f := fun u : Fin (m + 1) →₀ ℕ => u.sum fun _ e => e) hmem
  rw [snocFinsupp_sum] at hle
  exact hle

lemma eval₂_toPolyLast (m : ℕ) (P : MvPolynomial (Fin (m + 1)) R) (v : Fin m → R) (z : R) :
    (toPolyLast (R := R) m P).eval₂ (MvPolynomial.eval v) z =
      MvPolynomial.eval (Fin.snoc v z) P := by
  have hhom :
      (Polynomial.eval₂RingHom (MvPolynomial.eval v) z).comp (toPolyLast (R := R) m) =
        MvPolynomial.eval (Fin.snoc v z) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [toPolyLast_C]
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [toPolyLast_X_last]
      · intro j
        simp [toPolyLast_X_castSucc]
  exact RingHom.congr_fun hhom P

lemma sum_range_eval_toPolyLast_coeff (m : ℕ) (P : MvPolynomial (Fin (m + 1)) R)
    (d : ℕ) (hd : P.degreeOf (Fin.last m) ≤ d) (v : Fin m → R) (z : R) :
    (∑ k ∈ Finset.range (d + 1), MvPolynomial.eval v ((toPolyLast (R := R) m P).coeff k) * z ^ k) =
      MvPolynomial.eval (Fin.snoc v z) P := by
  rw [← eval₂_toPolyLast]
  symm
  apply Polynomial.eval₂_eq_sum_range'
  exact Nat.lt_succ_of_le ((toPolyLast_natDegree_le_degreeOf m P).trans hd)

end LastVariableExtraction

section SylvesterQuadratic

/-- Ascending-power `(d + 2) × (d + 2)` Sylvester matrix of a degree-`≤ d` polynomial
`P(z) = ∑_{k=0}^d p_k z^k` and a quadratic polynomial `Q(z) = q0 + q1 z + q2 z^2`.
Rows `0, 1` encode `P(z)` and `z P(z)`; rows `2, ..., d + 1` encode `z^s Q(z)` for
`s = 0, ..., d - 1`. -/
def sylvMat {A : Type*} [Zero A] (d : ℕ) (p : ℕ → A) (q0 q1 q2 : A) :
    Matrix (Fin (d + 2)) (Fin (d + 2)) A :=
  fun r c =>
    if r.val < 2 then
      if r.val ≤ c.val ∧ c.val - r.val ≤ d then p (c.val - r.val) else 0
    else
      if c.val = r.val - 2 then q0
      else if c.val = r.val - 1 then q1
      else if c.val = r.val then q2
      else 0

lemma mapMatrix_sylvMat {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (d : ℕ) (p : ℕ → A) (q0 q1 q2 : A) :
    f.mapMatrix (sylvMat d p q0 q1 q2) =
      sylvMat d (fun k => f (p k)) (f q0) (f q1) (f q2) := by
  ext r c
  change f (sylvMat d p q0 q1 q2 r c) = sylvMat d (fun k => f (p k)) (f q0) (f q1) (f q2) r c
  unfold sylvMat
  by_cases hr : r.val < 2
  · rw [if_pos hr, if_pos hr]
    by_cases hb : r.val ≤ c.val ∧ c.val - r.val ≤ d
    · rw [if_pos hb, if_pos hb]
    · rw [if_neg hb, if_neg hb, map_zero]
  · rw [if_neg hr, if_neg hr]
    by_cases h0 : c.val = r.val - 2
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : c.val = r.val - 1
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : c.val = r.val
        · rw [if_pos h2, if_pos h2]
        · rw [if_neg h2, if_neg h2, map_zero]

lemma map_sylvMat_det {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (d : ℕ) (p : ℕ → A) (q0 q1 q2 : A) :
    f (sylvMat d p q0 q1 q2).det =
      (sylvMat d (fun k => f (p k)) (f q0) (f q1) (f q2)).det := by
  rw [RingHom.map_det, mapMatrix_sylvMat]

/-- Vandermonde column vector `(1, z, z^2, ..., z^(d+1))`. -/
def vanderVec {A : Type*} [CommRing A] (d : ℕ) (z : A) : Fin (d + 2) → A :=
  fun c => z ^ c.val

lemma sylvMat_mulVec_vanderVec {A : Type*} [CommRing A] (d : ℕ)
    (p : ℕ → A) (q0 q1 q2 z : A)
    (hP : (∑ k ∈ Finset.range (d + 1), p k * z ^ k) = 0)
    (hQ : q0 + q1 * z + q2 * z ^ 2 = 0) :
    (sylvMat d p q0 q1 q2).mulVec (vanderVec d z) = 0 := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, vanderVec]
  by_cases hr : r.val < 2
  · have hr01 : r.val = 0 ∨ r.val = 1 := by omega
    rcases hr01 with hr0 | hr1
    · rw [Fin.sum_univ_castSucc]
      have hlast : sylvMat d p q0 q1 q2 r (Fin.last (d + 1)) = 0 := by
        unfold sylvMat
        simp [hr, hr0]
      rw [hlast, zero_mul, add_zero]
      have hbody :
          (∑ c : Fin (d + 1), sylvMat d p q0 q1 q2 r c.castSucc * z ^ c.castSucc.val) =
            ∑ c : Fin (d + 1), p c.val * z ^ c.val := by
        apply Finset.sum_congr rfl
        intro c _
        have hc : c.val ≤ d := Nat.lt_succ_iff.mp c.isLt
        unfold sylvMat
        simp [hr, hr0, hc]
      rw [hbody, Fin.sum_univ_eq_sum_range (fun k => p k * z ^ k) (d + 1)]
      exact hP
    · rw [Fin.sum_univ_succ]
      have hzero : sylvMat d p q0 q1 q2 r 0 = 0 := by
        unfold sylvMat
        simp [hr, hr1]
      rw [hzero, zero_mul, zero_add]
      have hbody :
          (∑ c : Fin (d + 1), sylvMat d p q0 q1 q2 r c.succ * z ^ c.succ.val) =
            (∑ c : Fin (d + 1), p c.val * z ^ c.val) * z := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro c _
        have hc : c.val ≤ d := Nat.lt_succ_iff.mp c.isLt
        unfold sylvMat
        simp [hr, hr1, hc, pow_succ, mul_assoc]
      rw [hbody, Fin.sum_univ_eq_sum_range (fun k => p k * z ^ k) (d + 1), hP, zero_mul]
  · have hr2 : 2 ≤ r.val := by omega
    let c0 : Fin (d + 2) := ⟨r.val - 2, by omega⟩
    let c1 : Fin (d + 2) := ⟨r.val - 1, by omega⟩
    let c2 : Fin (d + 2) := r
    have h01 : c0 ≠ c1 := by
      intro h; have := congrArg Fin.val h; simp [c0, c1] at this; omega
    have h02 : c0 ≠ c2 := by
      intro h; have := congrArg Fin.val h; simp [c0, c2] at this; omega
    have h12 : c1 ≠ c2 := by
      intro h; have := congrArg Fin.val h; simp [c1, c2] at this; omega
    have hsub :
        (∑ c : Fin (d + 2), sylvMat d p q0 q1 q2 r c * z ^ c.val) =
          ∑ c ∈ ({c0, c1, c2} : Finset (Fin (d + 2))), sylvMat d p q0 q1 q2 r c * z ^ c.val := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro c _ hc
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      have hne0 : c.val ≠ r.val - 2 := fun hv => hc.1 (Fin.ext hv)
      have hne1 : c.val ≠ r.val - 1 := fun hv => hc.2.1 (Fin.ext hv)
      have hne2 : c.val ≠ r.val := fun hv => hc.2.2 (Fin.ext hv)
      unfold sylvMat
      simp [hr, hne0, hne1, hne2]
    rw [hsub]
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    have hm0 : sylvMat d p q0 q1 q2 r c0 = q0 := by
      unfold sylvMat; simp [hr, c0]
    have hm1 : sylvMat d p q0 q1 q2 r c1 = q1 := by
      have hneq : r.val - 1 ≠ r.val - 2 := by omega
      unfold sylvMat; simp [hr, c1, hneq]
    have hm2 : sylvMat d p q0 q1 q2 r c2 = q2 := by
      have hneq0 : r.val ≠ r.val - 2 := by omega
      have hneq1 : r.val ≠ r.val - 1 := by omega
      unfold sylvMat; simp [hr, c2, hneq0, hneq1]
    rw [hm0, hm1, hm2]
    have h1 : c1.val = c0.val + 1 := by simp [c0, c1]; omega
    have h2 : c2.val = c0.val + 2 := by simp [c0, c2]; omega
    rw [h1, h2, pow_add, pow_add, pow_one]
    calc
      q0 * z ^ c0.val + (q1 * (z ^ c0.val * z) + q2 * (z ^ c0.val * z ^ 2))
          = (q0 + q1 * z + q2 * z ^ 2) * z ^ c0.val := by ring
      _ = 0 := by rw [hQ, zero_mul]

/-- Over ANY commutative ring `A` (no integral domain assumption required), if `P(z) = 0` and
`Q(z) = 0`, then the Sylvester resultant determinant vanishes via Cramer's rule on the
Vandermonde vector `(1, z, ..., z^(d+1))`. -/
theorem sylvMat_det_eq_zero_of_common_root {A : Type*} [CommRing A] (d : ℕ)
    (p : ℕ → A) (q0 q1 q2 z : A)
    (hP : (∑ k ∈ Finset.range (d + 1), p k * z ^ k) = 0)
    (hQ : q0 + q1 * z + q2 * z ^ 2 = 0) :
    (sylvMat d p q0 q1 q2).det = 0 := by
  let M := sylvMat d p q0 q1 q2
  let w := vanderVec d z
  have hMw : M.mulVec w = 0 := sylvMat_mulVec_vanderVec d p q0 q1 q2 z hP hQ
  have h1 : (M.det • (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) A)).mulVec w = 0 := by
    rw [← Matrix.adjugate_mul M, ← Matrix.mulVec_mulVec, hMw, Matrix.mulVec_zero]
  have h0 := congrFun h1 (0 : Fin (d + 2))
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul, w, vanderVec, Fin.val_zero, pow_zero, mul_one] at h0
  exact h0

end SylvesterQuadratic

section SemaevDefinitions

variable {R : Type*} [CommRing R]

/-- Quadratic leading coefficient `(u - v)^2` of `S_3(u, v, z)` in `z`. -/
noncomputable def s3C2 {σ : Type*} (u v : MvPolynomial σ R) : MvPolynomial σ R :=
  (u - v) ^ 2

/-- Linear coefficient `-2 ((u + v)(u v + a) + 2 b)` of `S_3(u, v, z)` in `z`. -/
noncomputable def s3C1 {σ : Type*} (a b : R) (u v : MvPolynomial σ R) : MvPolynomial σ R :=
  -(MvPolynomial.C 2 * ((u + v) * (u * v + MvPolynomial.C a) + MvPolynomial.C (2 * b)))

/-- Constant coefficient `(u v - a)^2 - 4 b (u + v)` of `S_3(u, v, z)` in `z`. -/
noncomputable def s3C0 {σ : Type*} (a b : R) (u v : MvPolynomial σ R) : MvPolynomial σ R :=
  (u * v - MvPolynomial.C a) ^ 2 - MvPolynomial.C (4 * b) * (u + v)

/-- The 3rd Semaev summation polynomial `S_3(x_0, x_1, x_2)` for `y^2 = x^3 + a x + b`. -/
noncomputable def S3 (a b : R) : MvPolynomial (Fin 3) R :=
  s3C2 (MvPolynomial.X 0) (MvPolynomial.X 1) * MvPolynomial.X 2 ^ 2
    + s3C1 a b (MvPolynomial.X 0) (MvPolynomial.X 1) * MvPolynomial.X 2
    + s3C0 a b (MvPolynomial.X 0) (MvPolynomial.X 1)

/-- Inclusion of the first `n + 2` variables into `Fin (n + 4)`. -/
def embedLeft (n : ℕ) : Fin (n + 2) → Fin (n + 4) :=
  fun i => ⟨i.val, by omega⟩

lemma embedLeft_injective (n : ℕ) : Function.Injective (embedLeft n) := by
  intro i j hij
  exact Fin.ext (by simpa [embedLeft] using congrArg Fin.val hij)

/-- The general recursive multivariate Semaev summation polynomial family
`Semaev a b n = S_{n+3} ∈ R[x_0, ..., x_{n+2}]` over an arbitrary `[CommRing R]`.
- Base `n = 0`: `S_3(x_0, x_1, x_2)`.
- Step `n + 1`: `(2^(n+1) + 2) × (2^(n+1) + 2)` Sylvester resultant eliminating `z` between
  `S_{n+3}(x_0, ..., x_{n+1}, z)` and `S_3(x_{n+2}, x_{n+3}, z)`. -/
noncomputable def Semaev (a b : R) : ∀ n : ℕ, MvPolynomial (Fin (n + 3)) R
  | 0 => S3 a b
  | n + 1 =>
    let P := toPolyLast (n + 2) (Semaev a b n)
    let p : ℕ → MvPolynomial (Fin (n + 4)) R :=
      fun k => MvPolynomial.rename (embedLeft n) (P.coeff k)
    let x1 : MvPolynomial (Fin (n + 4)) R := MvPolynomial.X ⟨n + 2, by omega⟩
    let x2 : MvPolynomial (Fin (n + 4)) R := MvPolynomial.X ⟨n + 3, by omega⟩
    (sylvMat (2 ^ (n + 1)) p (s3C0 a b x1 x2) (s3C1 a b x1 x2) (s3C2 x1 x2)).det

lemma Semaev_succ (a b : R) (n : ℕ) :
    Semaev a b (n + 1) =
      (sylvMat (2 ^ (n + 1))
        (fun k => MvPolynomial.rename (embedLeft n) ((toPolyLast (n + 2) (Semaev a b n)).coeff k))
        (s3C0 a b (MvPolynomial.X ⟨n + 2, by omega⟩) (MvPolynomial.X ⟨n + 3, by omega⟩))
        (s3C1 a b (MvPolynomial.X ⟨n + 2, by omega⟩) (MvPolynomial.X ⟨n + 3, by omega⟩))
        (s3C2 (MvPolynomial.X ⟨n + 2, by omega⟩) (MvPolynomial.X ⟨n + 3, by omega⟩))).det := rfl

/-- Recursive common-root chain witness `SemaevChain a b n v` for a tuple `v : Fin (n + 3) → R`:
- Base `n = 0`: `S_3(v 0, v 1, v 2) = 0`.
- Step `n + 1`: there exists an intermediate root `z : R` such that
  `SemaevChain a b n (v 0, ..., v (n+1), z)` and `S_3(v (n+2), v (n+3), z) = 0`. -/
def SemaevChain (a b : R) : ∀ n : ℕ, (Fin (n + 3) → R) → Prop
  | 0, v => MvPolynomial.eval v (S3 a b) = 0
  | n + 1, v =>
    ∃ z : R,
      SemaevChain a b n (Fin.snoc (fun i : Fin (n + 2) => v (embedLeft n i)) z) ∧
      MvPolynomial.eval ![v ⟨n + 2, by omega⟩, v ⟨n + 3, by omega⟩, z] (S3 a b) = 0

end SemaevDefinitions

section BaseIdentities

variable {R : Type*} [CommRing R]

lemma eval_s3C2 {σ : Type*} (u v : MvPolynomial σ R) (w : σ → R) :
    MvPolynomial.eval w (s3C2 u v) = (MvPolynomial.eval w u - MvPolynomial.eval w v) ^ 2 := by
  simp [s3C2]

lemma eval_s3C1 {σ : Type*} (a b : R) (u v : MvPolynomial σ R) (w : σ → R) :
    MvPolynomial.eval w (s3C1 a b u v) =
      -(2 * ((MvPolynomial.eval w u + MvPolynomial.eval w v) *
        (MvPolynomial.eval w u * MvPolynomial.eval w v + a) + 2 * b)) := by
  simp [s3C1]

lemma eval_s3C0 {σ : Type*} (a b : R) (u v : MvPolynomial σ R) (w : σ → R) :
    MvPolynomial.eval w (s3C0 a b u v) =
      (MvPolynomial.eval w u * MvPolynomial.eval w v - a) ^ 2 -
        4 * b * (MvPolynomial.eval w u + MvPolynomial.eval w v) := by
  simp [s3C0]

/-- Explicit closed-form base evaluation identity for `Semaev a b 0 = S_3`. -/
theorem Semaev_zero_eval (a b : R) (v : Fin 3 → R) :
    MvPolynomial.eval v (Semaev a b 0) =
      (v 0 - v 1) ^ 2 * v 2 ^ 2
        - 2 * ((v 0 + v 1) * (v 0 * v 1 + a) + 2 * b) * v 2
        + ((v 0 * v 1 - a) ^ 2 - 4 * b * (v 0 + v 1)) := by
  simp [Semaev, S3, s3C2, s3C1, s3C0]
  ring

/-- Manifestly symmetric expanded normal form of `S_3(x_0, x_1, x_2)`. -/
theorem Semaev_zero_eval_expanded (a b x0 x1 x2 : R) :
    MvPolynomial.eval ![x0, x1, x2] (Semaev a b 0) =
      (x0 ^ 2 * x1 ^ 2 + x0 ^ 2 * x2 ^ 2 + x1 ^ 2 * x2 ^ 2)
        - 2 * x0 * x1 * x2 * (x0 + x1 + x2)
        - 2 * a * (x0 * x1 + x0 * x2 + x1 * x2)
        - 4 * b * (x0 + x1 + x2) + a ^ 2 := by
  rw [Semaev_zero_eval]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  ring

theorem Semaev_zero_symm_01 (a b x0 x1 x2 : R) :
    MvPolynomial.eval ![x0, x1, x2] (Semaev a b 0) =
      MvPolynomial.eval ![x1, x0, x2] (Semaev a b 0) := by
  rw [Semaev_zero_eval_expanded, Semaev_zero_eval_expanded]
  ring

theorem Semaev_zero_symm_12 (a b x0 x1 x2 : R) :
    MvPolynomial.eval ![x0, x1, x2] (Semaev a b 0) =
      MvPolynomial.eval ![x0, x2, x1] (Semaev a b 0) := by
  rw [Semaev_zero_eval_expanded, Semaev_zero_eval_expanded]
  ring

/-- Algebraic chord-slope identity linking `S_3(x_0, x_1, x_2)` to the short-Weierstrass
curve equation `y^2 = x^3 + a x + b`. -/
theorem Semaev_zero_add_law_identity (a b x0 x1 x2 : R) :
    ((x0 - x1) ^ 2 * x2 - ((x0 + x1) * (x0 * x1 + a) + 2 * b)) ^ 2
        - 4 * (x0 ^ 3 + a * x0 + b) * (x1 ^ 3 + a * x1 + b) =
      (x0 - x1) ^ 2 * MvPolynomial.eval ![x0, x1, x2] (Semaev a b 0) := by
  rw [Semaev_zero_eval_expanded]
  ring

/-- If `(x_0, y_0)` and `(x_1, y_1)` lie on `y^2 = x^3 + a x + b` and `x_2` satisfies the
signed chord addition law `(x_0 - x_1)^2 (x_0 + x_1 + x_2) = (y_1 - s y_0)^2` (`s = ±1`),
then `(x_0 - x_1)^2 * S_3(x_0, x_1, x_2) = 0`. -/
theorem Semaev_zero_mul_sq_eq_zero_of_add_law (a b x0 y0 x1 y1 x2 s : R)
    (h0 : y0 ^ 2 = x0 ^ 3 + a * x0 + b)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hs : s ^ 2 = 1)
    (hadd : (x0 - x1) ^ 2 * (x0 + x1 + x2) = (y1 - s * y0) ^ 2) :
    (x0 - x1) ^ 2 * MvPolynomial.eval ![x0, x1, x2] (Semaev a b 0) = 0 := by
  rw [← Semaev_zero_add_law_identity, ← h0, ← h1]
  have hlin : (x0 - x1) ^ 2 * x2 - ((x0 + x1) * (x0 * x1 + a) + 2 * b) = -(2 * s * y0 * y1) := by
    have hdiff : (x0 - x1) ^ 2 * (x0 + x1 + x2) - (y0 ^ 2 + y1 ^ 2) = -(2 * s * y0 * y1) := by
      rw [hadd]
      calc
        (y1 - s * y0) ^ 2 - (y0 ^ 2 + y1 ^ 2) = (s ^ 2 - 1) * y0 ^ 2 - 2 * s * y0 * y1 := by ring
        _ = -(2 * s * y0 * y1) := by rw [hs]; ring
    rw [h0, h1] at hdiff
    calc
      (x0 - x1) ^ 2 * x2 - ((x0 + x1) * (x0 * x1 + a) + 2 * b)
          = (x0 - x1) ^ 2 * (x0 + x1 + x2) - ((x0 ^ 3 + a * x0 + b) + (x1 ^ 3 + a * x1 + b)) := by
            ring
      _ = -(2 * s * y0 * y1) := hdiff
  rw [hlin]
  calc
    (-(2 * s * y0 * y1)) ^ 2 - 4 * y0 ^ 2 * y1 ^ 2 = 4 * (s ^ 2 - 1) * y0 ^ 2 * y1 ^ 2 := by ring
    _ = 0 := by rw [hs]; ring

end BaseIdentities

section DegreeBounds

variable {R : Type*} [CommRing R]

lemma degreeOf_s3C2_le {σ : Type*} [DecidableEq σ] (i j k : σ) :
    (s3C2 (R := R) (MvPolynomial.X i) (MvPolynomial.X j)).degreeOf k ≤
      if k = i ∨ k = j then 2 else 0 := by
  unfold s3C2
  refine (degreeOf_pow_le k _ 2).trans ?_
  have hsub := degreeOf_sub_le k (MvPolynomial.X i : MvPolynomial σ R) (MvPolynomial.X j)
  have hi := degreeOf_X_le_ite (R := R) k i
  have hj := degreeOf_X_le_ite (R := R) k j
  by_cases h : k = i ∨ k = j
  · rw [if_pos h]
    have h1 : (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial σ R).degreeOf k ≤ 1 := by
      refine hsub.trans (max_le ?_ ?_)
      · exact hi.trans (by split_ifs <;> omega)
      · exact hj.trans (by split_ifs <;> omega)
    omega
  · rw [if_neg h]
    push_neg at h
    have h0 : (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial σ R).degreeOf k ≤ 0 := by
      refine hsub.trans (max_le ?_ ?_)
      · simpa [h.1] using hi
      · simpa [h.2] using hj
    omega

lemma degreeOf_s3C1_le {σ : Type*} [DecidableEq σ] (a b : R) {i j : σ} (hij : i ≠ j) (k : σ) :
    (s3C1 a b (MvPolynomial.X i) (MvPolynomial.X j)).degreeOf k ≤
      if k = i ∨ k = j then 2 else 0 := by
  unfold s3C1
  refine (degreeOf_neg_le k _).trans ?_
  refine (MvPolynomial.degreeOf_mul_le k _ _).trans ?_
  rw [MvPolynomial.degreeOf_C, zero_add]
  refine (MvPolynomial.degreeOf_add_le k _ _).trans ?_
  rw [MvPolynomial.degreeOf_C]
  refine max_le ?_ (Nat.zero_le _)
  refine (MvPolynomial.degreeOf_mul_le k _ _).trans ?_
  have hadd := MvPolynomial.degreeOf_add_le k (MvPolynomial.X i : MvPolynomial σ R) (MvPolynomial.X j)
  have hmul := MvPolynomial.degreeOf_mul_le k (MvPolynomial.X i : MvPolynomial σ R) (MvPolynomial.X j)
  have haddC := MvPolynomial.degreeOf_add_le k (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial σ R)
    (MvPolynomial.C a)
  rw [MvPolynomial.degreeOf_C] at haddC
  have hi := degreeOf_X_le_ite (R := R) k i
  have hj := degreeOf_X_le_ite (R := R) k j
  by_cases h : k = i ∨ k = j
  · rw [if_pos h]
    have h1 : (MvPolynomial.X i + MvPolynomial.X j : MvPolynomial σ R).degreeOf k ≤ 1 := by
      refine hadd.trans (max_le ?_ ?_)
      · exact hi.trans (by split_ifs <;> omega)
      · exact hj.trans (by split_ifs <;> omega)
    have h2 : (MvPolynomial.X i * MvPolynomial.X j + MvPolynomial.C a : MvPolynomial σ R).degreeOf k ≤ 1 := by
      refine haddC.trans (max_le ?_ (Nat.zero_le _))
      refine hmul.trans ?_
      rcases h with rfl | rfl
      · simp [hij] at hi hj; omega
      · simp [hij.symm] at hi hj; omega
    omega
  · rw [if_neg h]
    push_neg at h
    simp [h.1] at hi
    simp [h.2] at hj
    have h1 : (MvPolynomial.X i + MvPolynomial.X j : MvPolynomial σ R).degreeOf k ≤ 0 := by
      omega
    have h2 : (MvPolynomial.X i * MvPolynomial.X j + MvPolynomial.C a : MvPolynomial σ R).degreeOf k ≤ 0 := by
      omega
    omega

lemma degreeOf_s3C0_le {σ : Type*} [DecidableEq σ] (a b : R) {i j : σ} (hij : i ≠ j) (k : σ) :
    (s3C0 a b (MvPolynomial.X i) (MvPolynomial.X j)).degreeOf k ≤
      if k = i ∨ k = j then 2 else 0 := by
  unfold s3C0
  refine (degreeOf_sub_le k _ _).trans ?_
  have hi := degreeOf_X_le_ite (R := R) k i
  have hj := degreeOf_X_le_ite (R := R) k j
  have hmul := MvPolynomial.degreeOf_mul_le k (MvPolynomial.X i : MvPolynomial σ R) (MvPolynomial.X j)
  have hadd := MvPolynomial.degreeOf_add_le k (MvPolynomial.X i : MvPolynomial σ R) (MvPolynomial.X j)
  apply max_le
  · refine (degreeOf_pow_le k _ 2).trans ?_
    have hsub := degreeOf_sub_le k (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial σ R)
      (MvPolynomial.C a)
    rw [MvPolynomial.degreeOf_C] at hsub
    by_cases h : k = i ∨ k = j
    · rw [if_pos h]
      have h1 : (MvPolynomial.X i * MvPolynomial.X j - MvPolynomial.C a : MvPolynomial σ R).degreeOf k ≤ 1 := by
        refine hsub.trans (max_le ?_ (Nat.zero_le _))
        refine hmul.trans ?_
        rcases h with rfl | rfl
        · simp [hij] at hi hj; omega
        · simp [hij.symm] at hi hj; omega
      omega
    · rw [if_neg h]
      push_neg at h
      simp [h.1] at hi
      simp [h.2] at hj
      have h1 : (MvPolynomial.X i * MvPolynomial.X j - MvPolynomial.C a : MvPolynomial σ R).degreeOf k ≤ 0 := by
        omega
      omega
  · refine (MvPolynomial.degreeOf_mul_le k _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add]
    by_cases h : k = i ∨ k = j
    · rw [if_pos h]
      refine hadd.trans (max_le ?_ ?_)
      · exact hi.trans (by split_ifs <;> omega)
      · exact hj.trans (by split_ifs <;> omega)
    · rw [if_neg h]
      push_neg at h
      simp [h.1] at hi
      simp [h.2] at hj
      omega

lemma totalDegree_s3C2_le {σ : Type*} (i j : σ) :
    (s3C2 (R := R) (MvPolynomial.X i) (MvPolynomial.X j)).totalDegree ≤ 2 := by
  unfold s3C2
  refine (totalDegree_pow_le _ 2).trans ?_
  have hsub := totalDegree_sub_le (MvPolynomial.X i : MvPolynomial σ R) (MvPolynomial.X j)
  have hi : (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := totalDegree_X_le' i
  have hj : (MvPolynomial.X j : MvPolynomial σ R).totalDegree ≤ 1 := totalDegree_X_le' j
  have h1 : (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial σ R).totalDegree ≤ 1 :=
    hsub.trans (max_le hi hj)
  omega

lemma totalDegree_s3C1_le {σ : Type*} (a b : R) (i j : σ) :
    (s3C1 a b (MvPolynomial.X i) (MvPolynomial.X j)).totalDegree ≤ 3 := by
  unfold s3C1
  refine (totalDegree_neg_le _).trans ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  rw [MvPolynomial.totalDegree_C]
  refine max_le ?_ (Nat.zero_le _)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hi : (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := totalDegree_X_le' i
  have hj : (MvPolynomial.X j : MvPolynomial σ R).totalDegree ≤ 1 := totalDegree_X_le' j
  have h1 : (MvPolynomial.X i + MvPolynomial.X j : MvPolynomial σ R).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le hi hj)
  have h2 : (MvPolynomial.X i * MvPolynomial.X j + MvPolynomial.C a : MvPolynomial σ R).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    · rw [MvPolynomial.totalDegree_C]; omega
  omega

lemma totalDegree_s3C0_le {σ : Type*} (a b : R) (i j : σ) :
    (s3C0 a b (MvPolynomial.X i) (MvPolynomial.X j)).totalDegree ≤ 4 := by
  unfold s3C0
  refine (totalDegree_sub_le _ _).trans ?_
  have hi : (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := totalDegree_X_le' i
  have hj : (MvPolynomial.X j : MvPolynomial σ R).totalDegree ≤ 1 := totalDegree_X_le' j
  apply max_le
  · refine (totalDegree_pow_le _ 2).trans ?_
    have h1 : (MvPolynomial.X i * MvPolynomial.X j - MvPolynomial.C a : MvPolynomial σ R).totalDegree ≤ 2 := by
      refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      · rw [MvPolynomial.totalDegree_C]; omega
    omega
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    have h1 : (MvPolynomial.X i + MvPolynomial.X j : MvPolynomial σ R).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le hi hj)
    omega

lemma S3_degreeOf_le (a b : R) (k : Fin 3) : (S3 a b).degreeOf k ≤ 2 := by
  unfold S3
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hc2 := degreeOf_s3C2_le (R := R) (0 : Fin 3) 1 k
  have hc1 := degreeOf_s3C1_le a b h01 k
  have hc0 := degreeOf_s3C0_le a b h01 k
  have hx2 := degreeOf_X_le_ite (R := R) k (2 : Fin 3)
  refine (MvPolynomial.degreeOf_add_le k _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_add_le k _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.degreeOf_mul_le k _ _).trans ?_
      have hx2sq := degreeOf_pow_le k (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) R) 2
      fin_cases k <;> simp at hc2 hx2 hx2sq ⊢ <;> omega
    · refine (MvPolynomial.degreeOf_mul_le k _ _).trans ?_
      fin_cases k <;> simp at hc1 hx2 ⊢ <;> omega
  · fin_cases k <;> simp at hc0 ⊢ <;> omega

lemma S3_totalDegree_le (a b : R) : (S3 a b).totalDegree ≤ 4 := by
  unfold S3
  have hc2 := totalDegree_s3C2_le (R := R) (0 : Fin 3) 1
  have hc1 := totalDegree_s3C1_le a b (0 : Fin 3) 1
  have hc0 := totalDegree_s3C0_le a b (0 : Fin 3) 1
  have hx2 : (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) R).totalDegree ≤ 1 :=
    totalDegree_X_le' 2
  have hx2sq : ((MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) R) ^ 2).totalDegree ≤ 2 :=
    (totalDegree_pow_le _ 2).trans (by omega)
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ hc0)
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

lemma sum_ite_lt_two (d A B : ℕ) :
    (∑ r : Fin (d + 2), if r.val < 2 then A else B) = 2 * A + d * B := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : (∑ k : Fin d, if k.succ.succ.val < 2 then A else B) = d * B := by
    have hcongr : (∑ k : Fin d, if k.succ.succ.val < 2 then A else B) = ∑ _k : Fin d, B := by
      apply Finset.sum_congr rfl
      intro k _
      have : ¬ (k.succ.succ.val < 2) := by simp
      simp [this]
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hrest]
  simp
  ring

/-- Uniform per-variable degree bound for the general recursive Semaev family:
for every level `n : ℕ` and every coordinate `i : Fin (n + 3)`,
`(Semaev a b n).degreeOf i ≤ 2 ^ (n + 1)`. -/
theorem Semaev_degreeOf_le (a b : R) :
    ∀ (n : ℕ) (i : Fin (n + 3)), (Semaev a b n).degreeOf i ≤ 2 ^ (n + 1)
  | 0, i => by simpa [Semaev] using S3_degreeOf_le a b i
  | n + 1, i => by
    have ih := Semaev_degreeOf_le a b n
    rw [Semaev_succ]
    let d := 2 ^ (n + 1)
    let x1Idx : Fin (n + 4) := ⟨n + 2, by omega⟩
    let x2Idx : Fin (n + 4) := ⟨n + 3, by omega⟩
    have hx12 : x1Idx ≠ x2Idx := by
      intro h; have := congrArg Fin.val h; simp [x1Idx, x2Idx] at this
    by_cases hi : i.val < n + 2
    · let i0 : Fin (n + 2) := ⟨i.val, hi⟩
      have hi_eq : embedLeft n i0 = i := Fin.ext rfl
      have hnotx : ¬ (i = x1Idx ∨ i = x2Idx) := by
        rintro (rfl | rfl) <;> simp [x1Idx, x2Idx] at hi
      let B : Fin (d + 2) → ℕ := fun r => if r.val < 2 then d else 0
      refine (degreeOf_det_le _ i B ?_).trans ?_
      · intro r c
        unfold sylvMat
        dsimp only [B]
        by_cases hr : r.val < 2
        · simp only [hr, ↓reduceIte]
          split_ifs
          · rw [← hi_eq]
            refine (degreeOf_rename_apply_le (embedLeft_injective n) _ i0).trans ?_
            refine (degreeOf_toPolyLast_coeff_le (n + 2) (Semaev a b n) _ i0).trans ?_
            exact ih i0.castSucc
          · simp
        · simp only [hr, ↓reduceIte]
          split_ifs
          · simpa [hnotx] using degreeOf_s3C0_le a b hx12 i
          · simpa [hnotx] using degreeOf_s3C1_le a b hx12 i
          · simpa [hnotx] using degreeOf_s3C2_le (R := R) x1Idx x2Idx i
          · simp
      · rw [sum_ite_lt_two d d 0]
        dsimp only [d]
        ring_nf
        exact le_rfl
    · have hnotin : i ∉ Set.range (embedLeft n) := by
        rintro ⟨j, hj⟩
        have hval := congrArg Fin.val hj
        dsimp only [embedLeft] at hval
        omega
      let B : Fin (d + 2) → ℕ := fun r => if r.val < 2 then 0 else 2
      refine (degreeOf_det_le _ i B ?_).trans ?_
      · intro r c
        unfold sylvMat
        dsimp only [B]
        by_cases hr : r.val < 2
        · simp only [hr, ↓reduceIte]
          split_ifs
          · rw [degreeOf_rename_eq_zero_of_not_mem_range _ hnotin]
          · simp
        · simp only [hr, ↓reduceIte]
          split_ifs
          · exact (degreeOf_s3C0_le a b hx12 i).trans (by split_ifs <;> omega)
          · exact (degreeOf_s3C1_le a b hx12 i).trans (by split_ifs <;> omega)
          · exact (degreeOf_s3C2_le (R := R) x1Idx x2Idx i).trans (by split_ifs <;> omega)
          · simp
      · rw [sum_ite_lt_two d 0 2]
        dsimp only [d]
        ring_nf
        exact le_rfl

/-- Uniform total-degree bound for the general recursive Semaev family:
for every level `n : ℕ`, `(Semaev a b n).totalDegree ≤ (n + 2) * 2 ^ (n + 1)`.
Proved via the column-shift permutation cancellation identity `deg(M_{r,c}) + c ≤ cap(r) + r`. -/
theorem Semaev_totalDegree_le (a b : R) :
    ∀ n : ℕ, (Semaev a b n).totalDegree ≤ (n + 2) * 2 ^ (n + 1)
  | 0 => by simpa [Semaev] using S3_totalDegree_le a b
  | n + 1 => by
    have ih := Semaev_totalDegree_le a b n
    rw [Semaev_succ]
    refine (totalDegree_det_le_of_shifted_bound _
      (fun r : Fin (2 ^ (n + 1) + 2) => if r.val < 2 then (n + 2) * 2 ^ (n + 1) else 2) ?_).trans ?_
    · intro r c hne
      unfold sylvMat at hne ⊢
      by_cases hr : r.val < 2
      · simp only [hr, ↓reduceIte] at hne ⊢
        by_cases hband : r.val ≤ c.val ∧ c.val - r.val ≤ 2 ^ (n + 1)
        · rw [if_pos hband] at hne ⊢
          have hPne : (toPolyLast (n + 2) (Semaev a b n)).coeff (c.val - r.val) ≠ 0 := by
            intro h0
            apply hne
            rw [h0, map_zero]
          have hren := totalDegree_rename_le' (embedLeft n)
            ((toPolyLast (n + 2) (Semaev a b n)).coeff (c.val - r.val))
          have hcoeff := totalDegree_toPolyLast_coeff_add_le (n + 2) (Semaev a b n)
            (c.val - r.val) hPne
          have hbound :
              ((toPolyLast (n + 2) (Semaev a b n)).coeff (c.val - r.val)).totalDegree +
                (c.val - r.val) ≤ (n + 2) * 2 ^ (n + 1) := hcoeff.trans ih
          omega
        · rw [if_neg hband] at hne
          exact absurd rfl hne
      · simp only [hr, ↓reduceIte] at hne ⊢
        have hr2 : 2 ≤ r.val := by omega
        by_cases h0 : c.val = r.val - 2
        · simp only [h0, ↓reduceIte]
          have hq0 := totalDegree_s3C0_le a b (⟨n + 2, by omega⟩ : Fin (n + 4)) ⟨n + 3, by omega⟩
          omega
        · simp only [h0, ↓reduceIte] at hne ⊢
          by_cases h1 : c.val = r.val - 1
          · simp only [h1, ↓reduceIte]
            have hq1 := totalDegree_s3C1_le a b (⟨n + 2, by omega⟩ : Fin (n + 4)) ⟨n + 3, by omega⟩
            omega
          · simp only [h1, ↓reduceIte] at hne ⊢
            by_cases h2 : c.val = r.val
            · simp only [h2, ↓reduceIte]
              have hq2 := totalDegree_s3C2_le (R := R) (⟨n + 2, by omega⟩ : Fin (n + 4)) ⟨n + 3, by omega⟩
              omega
            · simp only [h2, ↓reduceIte] at hne
              exact absurd rfl hne
    · rw [sum_ite_lt_two (2 ^ (n + 1)) ((n + 2) * 2 ^ (n + 1)) 2]
      ring_nf
      exact le_rfl

end DegreeBounds

section ChainVanishing

variable {R : Type*} [CommRing R]

/-- Evaluation of `Semaev a b (n + 1)` at `v : Fin (n + 4) → R` equals the scalar
`(2^(n+1) + 2) × (2^(n+1) + 2)` Sylvester resultant determinant over `R`. -/
theorem eval_Semaev_succ_eq_sylvMat_det (a b : R) (n : ℕ) (v : Fin (n + 4) → R) :
    MvPolynomial.eval v (Semaev a b (n + 1)) =
      (sylvMat (2 ^ (n + 1))
        (fun k => MvPolynomial.eval (fun i : Fin (n + 2) => v (embedLeft n i))
          ((toPolyLast (n + 2) (Semaev a b n)).coeff k))
        ((v ⟨n + 2, by omega⟩ * v ⟨n + 3, by omega⟩ - a) ^ 2 -
          4 * b * (v ⟨n + 2, by omega⟩ + v ⟨n + 3, by omega⟩))
        (-(2 * ((v ⟨n + 2, by omega⟩ + v ⟨n + 3, by omega⟩) *
          (v ⟨n + 2, by omega⟩ * v ⟨n + 3, by omega⟩ + a) + 2 * b)))
        ((v ⟨n + 2, by omega⟩ - v ⟨n + 3, by omega⟩) ^ 2)).det := by
  rw [Semaev_succ, map_sylvMat_det (MvPolynomial.eval v)]
  apply congrArg Matrix.det
  congr 1
  · ext k
    exact MvPolynomial.eval_rename (embedLeft n) v _
  · simp [s3C0]
  · simp [s3C1]
  · simp [s3C2]

/-- Chain-implies-vanishing theorem over an arbitrary commutative ring `R`:
if `v : Fin (n + 3) → R` admits a common-root `SemaevChain a b n v`, then
`MvPolynomial.eval v (Semaev a b n) = 0`. -/
theorem Semaev_eval_eq_zero_of_chain (a b : R) :
    ∀ (n : ℕ) (v : Fin (n + 3) → R),
      SemaevChain a b n v → MvPolynomial.eval v (Semaev a b n) = 0
  | 0, v, h => by simpa [Semaev, SemaevChain] using h
  | n + 1, v, ⟨z, hchain, hs3⟩ => by
    rw [eval_Semaev_succ_eq_sylvMat_det]
    apply sylvMat_det_eq_zero_of_common_root _ _ _ _ _ z
    · rw [sum_range_eval_toPolyLast_coeff (n + 2) (Semaev a b n) (2 ^ (n + 1))
        (Semaev_degreeOf_le a b n (Fin.last (n + 2)))
        (fun i : Fin (n + 2) => v (embedLeft n i)) z]
      exact Semaev_eval_eq_zero_of_chain a b n _ hchain
    · have hs3' := hs3
      rw [← Semaev, Semaev_zero_eval] at hs3'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at hs3'
      rw [← hs3']
      ring

end ChainVanishing

end ECDLP.SemaevFamily
