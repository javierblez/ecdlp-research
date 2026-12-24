import Mathlib

/-!
# T-7617: General Recursive Semaev Family, Common-Root Chains, and Unconditional Signed-Sum Criterion

Unified standalone Lean 4 + Mathlib formalization assembling the three verified components of
branch R1 (T-7619/S-08345, T-7620/S-08398, T-7621/S-08413) plus explicit cross-layer bridges:

- **Part I (`ECDLP.SemaevFamily`)**: General recursive multivariate Semaev family
  `Semaev a b n = S_{n+3}` over any `[CommRing R]`, uniform per-variable degree bound `2^(n+1)`,
  total degree bound `(n+2) * 2^(n+1)`, `S_3` base identities, and `SemaevChain → eval = 0`.
- **Part II (`SemaevBridge`)**: General Sylvester resultant common-root iff over `[IsAlgClosed K]`,
  `S3`/`S4` degree preservation (`[t^4] S4Poly = S3^2`), `S4`/`S5` common-root chain iffs under
  explicit coordinate/degree hypotheses, and the affine short-Weierstrass signed-sum bridge.
- **Part III (`S5Unconditional`)**: Unconditional projective linear factorizations for `S3poly`
  and `S4poly`, exact fixed-degree `(2, 2)` and `(4, 2)` resultant formulas, and the unconditional
  signed-sum iff `S5evalFixed_eq_zero_iff_signed_sum` (including repeated-last-pair and 2-torsion)
  over any field with `(2 : F) ≠ 0` and no `IsAlgClosed`/distinct-x/global-discriminant hypotheses.
- **Part IV (`T7617Synthesis`)**: Cross-layer compatibility theorems connecting `SemaevFamily`,
  `SemaevBridge`, and `S5Unconditional`.

Pure algebraic/geometric formalization; no solver lower-bound or sub-sqrt ECDLP claim is made.
-/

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

/-!
# Semaev S4/S5 Common-Root Chain Criteria and Affine Short-Weierstrass Signed-Sum Bridge

This standalone Lean 4 + Mathlib formalization establishes:
1. An ascending-degree Sylvester resultant `sylvRes f g m n` and the general common-root
   equivalence `sylvRes_eq_zero_iff_exists_common_root` over any algebraically closed field `K`
   under exact-degree hypotheses `f.natDegree = m`, `g.natDegree = n` (`m, n > 0`).
2. Exact degree-preservation theorems for `S3Poly` (`x ≠ y → natDegree = 2`) and
   `S4Poly` (`S3eval a b x1 x2 x3 ≠ 0 → natDegree = 4`, via the leading-coefficient identity
   `(S4Poly a b x1 x2 x3).coeff 4 = (S3eval a b x1 x2 x3) ^ 2`), yielding the common-root
   chain equivalences `S4_eq_zero_iff_common_root`, `S5_eq_zero_iff_common_root`, and
   `S5_eq_zero_iff_common_root_chain`.
3. The affine short-Weierstrass point-sum / signed-sum bridge to Semaev `S3` over arbitrary
   fields (`S3eval_factor_addX`, `S3eval_factor_doubleX`, `S3eval_eq_zero_iff_signed_sum_points`,
   `S3eval_eq_zero_iff_signed_double_points`) and its lifting over algebraically closed fields
   for `S3`, `S4`, and `S5`.

All results are purely algebraic/geometric equivalences; no algorithmic or sub-sqrt ECDLP
claim is made.
-/

namespace SemaevBridge

open Polynomial Matrix WeierstrassCurve
open scoped BigOperators

/-! ## Section 1: Sylvester resultant and common-root criterion -/

section Sylvester

/-- Ascending-degree `(n + m) × (n + m)` Sylvester matrix for polynomials `f` (deg ≤ m)
and `g` (deg ≤ n). The first `n` columns contain shifted coefficients of `f`, and the
last `m` columns contain shifted coefficients of `g`. -/
noncomputable def sylvMat {R : Type*} [CommRing R] (f g : R[X]) (m n : ℕ) :
    Matrix (Fin (n + m)) (Fin (n + m)) R :=
  fun r c =>
    Fin.addCases
      (m := n) (n := m)
      (fun j => if (j : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) - (j : ℕ) ≤ m
        then f.coeff ((r : ℕ) - (j : ℕ)) else 0)
      (fun k => if (k : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) - (k : ℕ) ≤ n
        then g.coeff ((r : ℕ) - (k : ℕ)) else 0)
      c

/-- Resultant defined as the determinant of the ascending-degree Sylvester matrix. -/
noncomputable def sylvRes {R : Type*} [CommRing R] (f g : R[X]) (m n : ℕ) : R :=
  (sylvMat f g m n).det

private lemma band_sum_eval {R : Type*} [CommRing R] (f : R[X]) (m n : ℕ)
    (hm : f.natDegree ≤ m) (j : ℕ) (hj : j < n) (t : R) :
    (∑ r : Fin (n + m),
      (if j ≤ (r : ℕ) ∧ (r : ℕ) - j ≤ m then f.coeff ((r : ℕ) - j) else 0) * t ^ (r : ℕ)) =
      t ^ j * f.eval t := by
  have hite : ∀ r : Fin (n + m),
      (if j ≤ (r : ℕ) ∧ (r : ℕ) - j ≤ m then f.coeff ((r : ℕ) - j) else 0) * t ^ (r : ℕ) =
        if j ≤ (r : ℕ) ∧ (r : ℕ) - j ≤ m then f.coeff ((r : ℕ) - j) * t ^ (r : ℕ) else 0 := by
    intro r; split_ifs <;> simp
  simp_rw [hite]
  rw [← Finset.sum_filter]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hm), Finset.mul_sum]
  refine Finset.sum_bij'
    (fun (r : Fin (n + m)) _ => (r : ℕ) - j)
    (fun d hd => ⟨j + d, by
      have hd' : d < m + 1 := Finset.mem_range.mp hd
      omega⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro r hr
    have hband := (Finset.mem_filter.mp hr).2
    exact Finset.mem_range.mpr (by omega)
  · intro d hd
    have hd' : d < m + 1 := Finset.mem_range.mp hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp; omega
  · intro r hr
    have hband := (Finset.mem_filter.mp hr).2
    ext; dsimp; omega
  · intro d hd
    dsimp; omega
  · intro r hr
    have hband := (Finset.mem_filter.mp hr).2
    have hpow : t ^ (r : ℕ) = t ^ j * t ^ ((r : ℕ) - j) := by
      rw [← pow_add, Nat.add_sub_of_le hband.1]
    rw [hpow]
    ring

private lemma sylvMat_transpose_mulVec_vandermonde {R : Type*} [CommRing R]
    (f g : R[X]) (m n : ℕ) (hm : f.natDegree ≤ m) (hn : g.natDegree ≤ n) (t : R) :
    let v : Fin (n + m) → R := fun r => t ^ (r : ℕ)
    ∀ c : Fin (n + m),
      ((sylvMat f g m n)ᵀ.mulVec v) c =
        Fin.addCases (m := n) (n := m)
          (fun j => t ^ (j : ℕ) * f.eval t)
          (fun k => t ^ (k : ℕ) * g.eval t)
          c := by
  intro v c
  rw [Matrix.mulVec, dotProduct]
  cases c using Fin.addCases with
  | left j =>
      simp only [Matrix.transpose_apply, sylvMat, Fin.addCases_left]
      exact band_sum_eval f m n hm (j : ℕ) j.isLt t
  | right k =>
      simp only [Matrix.transpose_apply, sylvMat, Fin.addCases_right]
      have hcomm := band_sum_eval g n m hn (k : ℕ) k.isLt t
      have hsum : (∑ r : Fin (n + m),
          (if (k : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) - (k : ℕ) ≤ n
            then g.coeff ((r : ℕ) - (k : ℕ)) else 0) * t ^ (r : ℕ)) =
          ∑ r : Fin (m + n),
          (if (k : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) - (k : ℕ) ≤ n
            then g.coeff ((r : ℕ) - (k : ℕ)) else 0) * t ^ (r : ℕ) := by
        exact Fintype.sum_equiv (finCongr (Nat.add_comm n m)) _ _ (fun _ => rfl)
      rw [hsum]
      exact hcomm

theorem sylvRes_eq_zero_of_common_root {K : Type*} [Field K]
    (f g : K[X]) (m n : ℕ) (hm : f.natDegree ≤ m) (hn : g.natDegree ≤ n)
    (hnm : 0 < n + m) {t : K} (hf : f.eval t = 0) (hg : g.eval t = 0) :
    sylvRes f g m n = 0 := by
  let v : Fin (n + m) → K := fun r => t ^ (r : ℕ)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 : v ⟨0, hnm⟩ = 0 := congrFun hv0 ⟨0, hnm⟩
    simp [v] at h0
  have hmul : (sylvMat f g m n)ᵀ.mulVec v = 0 := by
    ext c
    rw [sylvMat_transpose_mulVec_vandermonde f g m n hm hn t c]
    cases c using Fin.addCases with
    | left j => simp [hf]
    | right k => simp [hg]
  have hdetT : (sylvMat f g m n)ᵀ.det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hmul⟩
  rw [sylvRes, ← Matrix.det_transpose]
  exact hdetT

private noncomputable def vecLeft {R : Type*} [CommRing R] (m n : ℕ) (w : Fin (n + m) → R) : R[X] :=
  ∑ j : Fin n, C (w (Fin.castAdd m j)) * X ^ (j : ℕ)

private noncomputable def vecRight {R : Type*} [CommRing R] (m n : ℕ) (w : Fin (n + m) → R) : R[X] :=
  ∑ k : Fin m, C (w (Fin.natAdd n k)) * X ^ (k : ℕ)

private lemma poly_coeff_finset_sum {R ι : Type*} [CommRing R] (s : Finset ι)
    (F : ι → R[X]) (d : ℕ) :
    (∑ i ∈ s, F i).coeff d = ∑ i ∈ s, (F i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma coeff_vecLeft {R : Type*} [CommRing R] (m n : ℕ) (w : Fin (n + m) → R) (d : ℕ) :
    (vecLeft m n w).coeff d =
      if h : d < n then w (Fin.castAdd m ⟨d, h⟩) else 0 := by
  unfold vecLeft
  rw [poly_coeff_finset_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨d, h⟩ : Fin n)]
    · simp [Polynomial.coeff_C_mul_X_pow]
    · intro j _ hne
      have hval : (j : ℕ) ≠ d := fun heq => hne (Fin.ext heq)
      simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hval]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · apply Finset.sum_eq_zero
    intro j _
    have hval : (j : ℕ) ≠ d := by omega
    simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hval]

private lemma coeff_vecRight {R : Type*} [CommRing R] (m n : ℕ) (w : Fin (n + m) → R) (d : ℕ) :
    (vecRight m n w).coeff d =
      if h : d < m then w (Fin.natAdd n ⟨d, h⟩) else 0 := by
  unfold vecRight
  rw [poly_coeff_finset_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨d, h⟩ : Fin m)]
    · simp [Polynomial.coeff_C_mul_X_pow]
    · intro k _ hne
      have hval : (k : ℕ) ≠ d := fun heq => hne (Fin.ext heq)
      simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hval]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · apply Finset.sum_eq_zero
    intro k _
    have hval : (k : ℕ) ≠ d := by omega
    simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hval]

private lemma natDegree_vecLeft_lt {R : Type*} [CommRing R] (m n : ℕ) (hn : 0 < n)
    (w : Fin (n + m) → R) :
    (vecLeft m n w).natDegree < n := by
  have hle : (vecLeft m n w).natDegree ≤ n - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro d hd
    rw [coeff_vecLeft]
    have hnot : ¬ d < n := by omega
    simp [hnot]
  omega

private lemma natDegree_vecRight_lt {R : Type*} [CommRing R] (m n : ℕ) (hm : 0 < m)
    (w : Fin (n + m) → R) :
    (vecRight m n w).natDegree < m := by
  have hle : (vecRight m n w).natDegree ≤ m - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro d hd
    rw [coeff_vecRight]
    have hnot : ¬ d < m := by omega
    simp [hnot]
  omega

private lemma coeff_C_mul_X_pow_mul {R : Type*} [CommRing R] (a : R) (j : ℕ) (f : R[X]) (r : ℕ) :
    (C a * X ^ j * f).coeff r = if j ≤ r then a * f.coeff (r - j) else 0 := by
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  split_ifs <;> simp

private lemma sylvMat_mulVec_eq_coeff {R : Type*} [CommRing R]
    (f g : R[X]) (m n : ℕ) (hm : f.natDegree ≤ m) (hn : g.natDegree ≤ n)
    (w : Fin (n + m) → R) (r : Fin (n + m)) :
    ((sylvMat f g m n).mulVec w) r =
      (vecLeft m n w * f + vecRight m n w * g).coeff (r : ℕ) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  rw [Polynomial.coeff_add, vecLeft, vecRight, Finset.sum_mul, Finset.sum_mul,
    poly_coeff_finset_sum, poly_coeff_finset_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    simp only [sylvMat, Fin.addCases_left]
    rw [coeff_C_mul_X_pow_mul]
    by_cases h1 : (j : ℕ) ≤ (r : ℕ)
    · by_cases h2 : (r : ℕ) - (j : ℕ) ≤ m
      · rw [if_pos ⟨h1, h2⟩, if_pos h1, mul_comm]
      · rw [if_neg (fun h => h2 h.2), if_pos h1, zero_mul]
        have hlt : f.natDegree < (r : ℕ) - (j : ℕ) := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul]
  · apply Finset.sum_congr rfl
    intro k _
    simp only [sylvMat, Fin.addCases_right]
    rw [coeff_C_mul_X_pow_mul]
    by_cases h1 : (k : ℕ) ≤ (r : ℕ)
    · by_cases h2 : (r : ℕ) - (k : ℕ) ≤ n
      · rw [if_pos ⟨h1, h2⟩, if_pos h1, mul_comm]
      · rw [if_neg (fun h => h2 h.2), if_pos h1, zero_mul]
        have hlt : g.natDegree < (r : ℕ) - (k : ℕ) := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul]

private lemma sylvMat_mulVec_zero_imp_poly_zero {R : Type*} [CommRing R]
    (f g : R[X]) (m n : ℕ) (hm : f.natDegree ≤ m) (hn : g.natDegree ≤ n)
    (hm_pos : 0 < m) (hn_pos : 0 < n) (w : Fin (n + m) → R)
    (hw : (sylvMat f g m n).mulVec w = 0) :
    vecLeft m n w * f + vecRight m n w * g = 0 := by
  ext d
  rw [Polynomial.coeff_zero]
  by_cases hd : d < n + m
  · have h := congrFun hw ⟨d, hd⟩
    rw [sylvMat_mulVec_eq_coeff f g m n hm hn w ⟨d, hd⟩] at h
    exact h
  · have hdeg1 : (vecLeft m n w * f).natDegree < n + m := by
      calc (vecLeft m n w * f).natDegree
          ≤ (vecLeft m n w).natDegree + f.natDegree := Polynomial.natDegree_mul_le
        _ < n + m := by have := natDegree_vecLeft_lt m n hn_pos w; omega
    have hdeg2 : (vecRight m n w * g).natDegree < n + m := by
      calc (vecRight m n w * g).natDegree
          ≤ (vecRight m n w).natDegree + g.natDegree := Polynomial.natDegree_mul_le
        _ < n + m := by have := natDegree_vecRight_lt m n hm_pos w; omega
    have hdeg : (vecLeft m n w * f + vecRight m n w * g).natDegree < n + m := by
      calc (vecLeft m n w * f + vecRight m n w * g).natDegree
          ≤ max (vecLeft m n w * f).natDegree (vecRight m n w * g).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ < n + m := max_lt hdeg1 hdeg2
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- General common-root criterion for the Sylvester resultant over an algebraically closed
field `K` under exact-degree hypotheses `f.natDegree = m`, `g.natDegree = n` (`m, n > 0`). -/
theorem sylvRes_eq_zero_iff_exists_common_root {K : Type*} [Field K] [IsAlgClosed K]
    (f g : K[X]) (m n : ℕ) (hm : f.natDegree = m) (hn : g.natDegree = n)
    (hm_pos : 0 < m) (hn_pos : 0 < n) :
    sylvRes f g m n = 0 ↔ ∃ t : K, f.eval t = 0 ∧ g.eval t = 0 := by
  classical
  constructor
  · intro hres
    obtain ⟨w, hw_ne, hw_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hres
    have hpoly : vecLeft m n w * f + vecRight m n w * g = 0 :=
      sylvMat_mulVec_zero_imp_poly_zero f g m n hm.le hn.le hm_pos hn_pos w hw_zero
    have hf_ne : f ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hm; omega
    have hg_ne : g ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hn; omega
    have hu_ne : vecLeft m n w ≠ 0 := by
      intro hu0
      rw [hu0, zero_mul, zero_add] at hpoly
      have hv0 : vecRight m n w = 0 := (mul_eq_zero.mp hpoly).resolve_right hg_ne
      apply hw_ne
      ext c
      cases c using Fin.addCases with
      | left j =>
          have hcj := congrArg (fun p : K[X] => p.coeff (j : ℕ)) hu0
          rw [coeff_vecLeft, dif_pos j.isLt] at hcj
          simpa using hcj
      | right k =>
          have hck := congrArg (fun p : K[X] => p.coeff (k : ℕ)) hv0
          rw [coeff_vecRight, dif_pos k.isLt] at hck
          simpa using hck
    let d : K[X] := EuclideanDomain.gcd f g
    by_cases hd0 : d.natDegree = 0
    · exfalso
      have hd_ne : d ≠ 0 := by
        intro h0
        exact hf_ne (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      have hd_eq : d = C (d.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hc_ne : d.coeff 0 ≠ 0 := by
        intro hc0
        apply hd_ne
        rw [hd_eq, hc0, map_zero]
      have hbez : d = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g :=
        EuclideanDomain.gcd_eq_gcd_ab f g
      have huf : vecLeft m n w * f = -(vecRight m n w * g) := eq_neg_of_add_eq_zero_left hpoly
      have hdvd : g ∣ d * vecLeft m n w := by
        refine ⟨vecLeft m n w * EuclideanDomain.gcdB f g -
          vecRight m n w * EuclideanDomain.gcdA f g, ?_⟩
        calc d * vecLeft m n w
            = (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) *
                vecLeft m n w := by rw [hbez]
          _ = (vecLeft m n w * f) * EuclideanDomain.gcdA f g +
                g * (vecLeft m n w * EuclideanDomain.gcdB f g) := by ring
          _ = (-(vecRight m n w * g)) * EuclideanDomain.gcdA f g +
                g * (vecLeft m n w * EuclideanDomain.gcdB f g) := by rw [huf]
          _ = g * (vecLeft m n w * EuclideanDomain.gcdB f g -
                vecRight m n w * EuclideanDomain.gcdA f g) := by ring
      have hdvd_u : g ∣ vecLeft m n w := by
        rcases hdvd with ⟨q, hq⟩
        refine ⟨C (d.coeff 0)⁻¹ * q, ?_⟩
        have hinv : C (d.coeff 0)⁻¹ * d = 1 := by
          calc C (d.coeff 0)⁻¹ * d
              = C (d.coeff 0)⁻¹ * C (d.coeff 0) := congrArg (C (d.coeff 0)⁻¹ * ·) hd_eq
            _ = C ((d.coeff 0)⁻¹ * d.coeff 0) := by rw [← map_mul]
            _ = C 1 := by rw [inv_mul_cancel₀ hc_ne]
            _ = 1 := map_one C
        have hmul : C (d.coeff 0)⁻¹ * (d * vecLeft m n w) =
            C (d.coeff 0)⁻¹ * (g * q) := congrArg (C (d.coeff 0)⁻¹ * ·) hq
        calc vecLeft m n w = 1 * vecLeft m n w := (one_mul _).symm
          _ = (C (d.coeff 0)⁻¹ * d) * vecLeft m n w := by rw [hinv]
          _ = C (d.coeff 0)⁻¹ * (d * vecLeft m n w) := by ring
          _ = C (d.coeff 0)⁻¹ * (g * q) := hmul
          _ = g * (C (d.coeff 0)⁻¹ * q) := by ring
      have hdeg_le : g.natDegree ≤ (vecLeft m n w).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd_u hu_ne
      have hdeg_lt : (vecLeft m n w).natDegree < n := natDegree_vecLeft_lt m n hn_pos w
      omega
    · have hd_deg : d.degree ≠ 0 := by
        intro h
        exact hd0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h))
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root d hd_deg
      have ht_eval : d.eval t = 0 := Polynomial.IsRoot.def.mp ht
      obtain ⟨qf, hqf⟩ := EuclideanDomain.gcd_dvd_left f g
      obtain ⟨qg, hqg⟩ := EuclideanDomain.gcd_dvd_right f g
      refine ⟨t, ?_, ?_⟩
      · rw [hqf, Polynomial.eval_mul, ht_eval, zero_mul]
      · rw [hqg, Polynomial.eval_mul, ht_eval, zero_mul]
  · rintro ⟨t, hf, hg⟩
    exact sylvRes_eq_zero_of_common_root f g m n hm.le hn.le (by omega) hf hg

private lemma coeff_quad {R : Type*} [CommRing R] (c2 c1 c0 : R) (d : ℕ) :
    (C c2 * X ^ 2 + C c1 * X + C c0).coeff d =
      if d = 0 then c0 else if d = 1 then c1 else if d = 2 then c2 else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  rcases d with _ | _ | _ | d <;> simp

/-- Explicit closed-form formula for the `(2, 2)` Sylvester resultant of two quadratics. -/
theorem sylvRes_two_two {R : Type*} [CommRing R] (a2 a1 a0 b2 b1 b0 : R) :
    sylvRes (C a2 * X ^ 2 + C a1 * X + C a0) (C b2 * X ^ 2 + C b1 * X + C b0) 2 2 =
      (a2 * b0 - a0 * b2) ^ 2 - (a2 * b1 - a1 * b2) * (a1 * b0 - a0 * b1) := by
  unfold sylvRes
  let f : R[X] := C a2 * X ^ 2 + C a1 * X + C a0
  let g : R[X] := C b2 * X ^ 2 + C b1 * X + C b0
  have hM : sylvMat f g 2 2 = !![a0, 0, b0, 0; a1, a0, b1, b0; a2, a1, b2, b1; 0, a2, 0, b2] := by
    ext r c
    cases c using Fin.addCases with
    | left j =>
        simp only [sylvMat, Fin.addCases_left]
        fin_cases r <;> fin_cases j <;>
          simp [f, coeff_quad]
    | right k =>
        simp only [sylvMat, Fin.addCases_right]
        fin_cases r <;> fin_cases k <;>
          simp [g, coeff_quad]
  rw [hM, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.succAbove, Fin.isValue]
  norm_num [Fin.lt_def]
  ring

end Sylvester

/-! ## Section 2: Semaev `S_3`, `S_4`, `S_5` definitions, degree preservation, and chain iffs -/

section SemaevChain

/-- Scalar Semaev summation polynomial `S_3(x, y, z)` for `y^2 = x^3 + a x + b`. -/
def S3eval {R : Type*} [CommRing R] (a b x y z : R) : R :=
  (x - y) ^ 2 * z ^ 2 - 2 * ((x + y) * (x * y + a) + 2 * b) * z +
    ((x * y - a) ^ 2 - 4 * b * (x + y))

theorem S3eval_symm_xy {R : Type*} [CommRing R] (a b x y z : R) :
    S3eval a b x y z = S3eval a b y x z := by
  unfold S3eval; ring

theorem S3eval_symm_yz {R : Type*} [CommRing R] (a b x y z : R) :
    S3eval a b x y z = S3eval a b x z y := by
  unfold S3eval; ring

theorem S3eval_symm_xz {R : Type*} [CommRing R] (a b x y z : R) :
    S3eval a b x y z = S3eval a b z y x := by
  unfold S3eval; ring

/-- Pair coefficients `A, B, C` of `S_3(x, y, Z)` viewed as a quadratic in `Z`. -/
def pairA {R : Type*} [CommRing R] (x y : R) : R := (x - y) ^ 2
def pairB {R : Type*} [CommRing R] (a b x y : R) : R := -2 * ((x + y) * (x * y + a) + 2 * b)
def pairC {R : Type*} [CommRing R] (a b x y : R) : R := (x * y - a) ^ 2 - 4 * b * (x + y)

/-- Univariate Semaev polynomial `Z ↦ S_3(x, y, Z)`. -/
noncomputable def S3Poly {R : Type*} [CommRing R] (a b x y : R) : R[X] :=
  C (pairA x y) * X ^ 2 + C (pairB a b x y) * X + C (pairC a b x y)

theorem S3Poly_eval {R : Type*} [CommRing R] (a b x y z : R) :
    (S3Poly a b x y).eval z = S3eval a b x y z := by
  simp only [S3Poly, S3eval, pairA, pairB, pairC, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

private lemma quad_natDegree_le_two {R : Type*} [CommRing R] (c2 c1 c0 : R) :
    (C c2 * X ^ 2 + C c1 * X + C c0).natDegree ≤ 2 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro d hd
  rw [coeff_quad]
  have h0 : d ≠ 0 := by omega
  have h1 : d ≠ 1 := by omega
  have h2 : d ≠ 2 := by omega
  simp [h0, h1, h2]

theorem S3Poly_natDegree_eq_two {K : Type*} [Field K] (a b x y : K) (hxy : x ≠ y) :
    (S3Poly a b x y).natDegree = 2 := by
  have hA : pairA x y ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hxy)
  have hle : (S3Poly a b x y).natDegree ≤ 2 := quad_natDegree_le_two _ _ _
  have hc2 : (S3Poly a b x y).coeff 2 ≠ 0 := by
    rw [S3Poly, coeff_quad]; simpa using hA
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc2)

/-- Scalar Semaev `S_4(x1, x2, x3, x4)` defined as the `(2, 2)` Sylvester resultant of
`S3Poly(x1, x2)` and `S3Poly(x3, x4)`. -/
noncomputable def S4eval {R : Type*} [CommRing R] (a b x1 x2 x3 x4 : R) : R :=
  sylvRes (S3Poly a b x1 x2) (S3Poly a b x3 x4) 2 2

theorem S4eval_eq_formula {R : Type*} [CommRing R] (a b x1 x2 x3 x4 : R) :
    S4eval a b x1 x2 x3 x4 =
      (pairA x1 x2 * pairC a b x3 x4 - pairC a b x1 x2 * pairA x3 x4) ^ 2 -
        (pairA x1 x2 * pairB a b x3 x4 - pairB a b x1 x2 * pairA x3 x4) *
        (pairB a b x1 x2 * pairC a b x3 x4 - pairC a b x1 x2 * pairB a b x3 x4) := by
  unfold S4eval S3Poly
  exact sylvRes_two_two (pairA x1 x2) (pairB a b x1 x2) (pairC a b x1 x2)
    (pairA x3 x4) (pairB a b x3 x4) (pairC a b x3 x4)

/-- `S_4` common-root iff over an algebraically closed field `K`, under the explicit
degree-preservation hypotheses `x1 ≠ x2` and `x3 ≠ x4`. -/
theorem S4_eq_zero_iff_common_root {K : Type*} [Field K] [IsAlgClosed K]
    (a b x1 x2 x3 x4 : K) (h12 : x1 ≠ x2) (h34 : x3 ≠ x4) :
    S4eval a b x1 x2 x3 x4 = 0 ↔
      ∃ t : K, S3eval a b x1 x2 t = 0 ∧ S3eval a b x3 x4 t = 0 := by
  unfold S4eval
  rw [sylvRes_eq_zero_iff_exists_common_root (S3Poly a b x1 x2) (S3Poly a b x3 x4) 2 2
    (S3Poly_natDegree_eq_two a b x1 x2 h12) (S3Poly_natDegree_eq_two a b x3 x4 h34)
    (by decide) (by decide)]
  simp only [S3Poly_eval]

/-- Polynomial `t ↦ pairA x3 t`, `pairB a b x3 t`, `pairC a b x3 t` as quadratics in `t`. -/
noncomputable def pairAPoly {R : Type*} [CommRing R] (x3 : R) : R[X] :=
  C (1 : R) * X ^ 2 + C (-2 * x3) * X + C (x3 ^ 2)

noncomputable def pairBPoly {R : Type*} [CommRing R] (a b x3 : R) : R[X] :=
  C (-2 * x3) * X ^ 2 + C (-2 * (x3 ^ 2 + a)) * X + C (-2 * (x3 * a + 2 * b))

noncomputable def pairCPoly {R : Type*} [CommRing R] (a b x3 : R) : R[X] :=
  C (x3 ^ 2) * X ^ 2 + C (-2 * x3 * a - 4 * b) * X + C (a ^ 2 - 4 * b * x3)

/-- Univariate Semaev polynomial `t ↦ S_4(x1, x2, x3, t)` of degree ≤ 4. -/
noncomputable def S4Poly {R : Type*} [CommRing R] (a b x1 x2 x3 : R) : R[X] :=
  let A1 := C (pairA x1 x2)
  let B1 := C (pairB a b x1 x2)
  let C1 := C (pairC a b x1 x2)
  let A2 := pairAPoly x3
  let B2 := pairBPoly a b x3
  let C2 := pairCPoly a b x3
  (A1 * C2 - C1 * A2) ^ 2 - (A1 * B2 - B1 * A2) * (B1 * C2 - C1 * B2)

theorem S4Poly_eval {R : Type*} [CommRing R] (a b x1 x2 x3 t : R) :
    (S4Poly a b x1 x2 x3).eval t = S4eval a b x1 x2 x3 t := by
  rw [S4eval_eq_formula]
  have hA2 : (pairAPoly x3).eval t = pairA x3 t := by
    simp [pairAPoly, pairA]; ring
  have hB2 : (pairBPoly a b x3).eval t = pairB a b x3 t := by
    simp [pairBPoly, pairB]; ring
  have hC2 : (pairCPoly a b x3).eval t = pairC a b x3 t := by
    simp [pairCPoly, pairC]; ring
  simp only [S4Poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_C, hA2, hB2, hC2]

private lemma coeff_mul_four_of_deg_le_two {R : Type*} [CommRing R] (p q : R[X])
    (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2) :
    (p * q).coeff 4 = p.coeff 2 * q.coeff 2 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) 4]
  rw [Finset.sum_eq_single 2]
  · intro i hi hne
    have hi_le : i ≤ 4 := by
      have := Finset.mem_range.mp hi; omega
    by_cases hgt : 2 < i
    · have hp0 : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hp0]
    · have hlt : 2 < 4 - i := by omega
      have hq0 : q.coeff (4 - i) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hq0]
  · intro habs
    exact absurd (Finset.mem_range.mpr (by decide)) habs

private lemma S4Poly_natDegree_le_four {R : Type*} [CommRing R] (a b x1 x2 x3 : R) :
    (S4Poly a b x1 x2 x3).natDegree ≤ 4 := by
  have hA : (pairAPoly x3).natDegree ≤ 2 := quad_natDegree_le_two _ _ _
  have hB : (pairBPoly a b x3).natDegree ≤ 2 := quad_natDegree_le_two _ _ _
  have hC : (pairCPoly a b x3).natDegree ≤ 2 := quad_natDegree_le_two _ _ _
  have hmulC : ∀ (c : R) (p : R[X]), p.natDegree ≤ 2 → (C c * p).natDegree ≤ 2 := fun c p hp =>
    (Polynomial.natDegree_C_mul_le c p).trans hp
  have hP : (C (pairA x1 x2) * pairCPoly a b x3 - C (pairC a b x1 x2) * pairAPoly x3).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (hmulC _ _ hC) (hmulC _ _ hA))
  have hQ : (C (pairA x1 x2) * pairBPoly a b x3 - C (pairB a b x1 x2) * pairAPoly x3).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (hmulC _ _ hB) (hmulC _ _ hA))
  have hR : (C (pairB a b x1 x2) * pairCPoly a b x3 - C (pairC a b x1 x2) * pairBPoly a b x3).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (hmulC _ _ hC) (hmulC _ _ hB))
  unfold S4Poly
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [pow_two]; exact Polynomial.natDegree_mul_le.trans (by omega)
  · exact Polynomial.natDegree_mul_le.trans (by omega)

/-- Exact leading coefficient of `S4Poly`: the `t^4` coefficient of `S_4(x1, x2, x3, t)` is
identically `(S_3(a, b, x1, x2, x3))^2`. -/
theorem S4Poly_coeff_four {R : Type*} [CommRing R] (a b x1 x2 x3 : R) :
    (S4Poly a b x1 x2 x3).coeff 4 = (S3eval a b x1 x2 x3) ^ 2 := by
  have hA : (pairAPoly x3).natDegree ≤ 2 := quad_natDegree_le_two _ _ _
  have hB : (pairBPoly a b x3).natDegree ≤ 2 := quad_natDegree_le_two _ _ _
  have hC : (pairCPoly a b x3).natDegree ≤ 2 := quad_natDegree_le_two _ _ _
  have hmulC : ∀ (c : R) (p : R[X]), p.natDegree ≤ 2 → (C c * p).natDegree ≤ 2 := fun c p hp =>
    (Polynomial.natDegree_C_mul_le c p).trans hp
  let P := C (pairA x1 x2) * pairCPoly a b x3 - C (pairC a b x1 x2) * pairAPoly x3
  let Q := C (pairA x1 x2) * pairBPoly a b x3 - C (pairB a b x1 x2) * pairAPoly x3
  let R' := C (pairB a b x1 x2) * pairCPoly a b x3 - C (pairC a b x1 x2) * pairBPoly a b x3
  have hP : P.natDegree ≤ 2 := (Polynomial.natDegree_sub_le _ _).trans (max_le (hmulC _ _ hC) (hmulC _ _ hA))
  have hQ : Q.natDegree ≤ 2 := (Polynomial.natDegree_sub_le _ _).trans (max_le (hmulC _ _ hB) (hmulC _ _ hA))
  have hR : R'.natDegree ≤ 2 := (Polynomial.natDegree_sub_le _ _).trans (max_le (hmulC _ _ hC) (hmulC _ _ hB))
  have hcA : (pairAPoly x3).coeff 2 = 1 := by rw [pairAPoly, coeff_quad]; simp
  have hcB : (pairBPoly a b x3).coeff 2 = -2 * x3 := by rw [pairBPoly, coeff_quad]; simp
  have hcC : (pairCPoly a b x3).coeff 2 = x3 ^ 2 := by rw [pairCPoly, coeff_quad]; simp
  have hP2 : P.coeff 2 = pairA x1 x2 * x3 ^ 2 - pairC a b x1 x2 := by
    simp [P, Polynomial.coeff_C_mul, hcA, hcC]
  have hQ2 : Q.coeff 2 = pairA x1 x2 * (-2 * x3) - pairB a b x1 x2 := by
    simp [Q, Polynomial.coeff_C_mul, hcA, hcB]
  have hR2 : R'.coeff 2 = pairB a b x1 x2 * x3 ^ 2 - pairC a b x1 x2 * (-2 * x3) := by
    simp [R', Polynomial.coeff_C_mul, hcB, hcC]
  change (P ^ 2 - Q * R').coeff 4 = (S3eval a b x1 x2 x3) ^ 2
  rw [Polynomial.coeff_sub, pow_two, coeff_mul_four_of_deg_le_two P P hP hP,
    coeff_mul_four_of_deg_le_two Q R' hQ hR, hP2, hQ2, hR2]
  unfold S3eval pairA pairB pairC
  ring

/-- Degree preservation for `S4Poly`: `(S4Poly a b x1 x2 x3).natDegree = 4` whenever
`S3eval a b x1 x2 x3 ≠ 0`. -/
theorem S4Poly_natDegree_eq_four {K : Type*} [Field K] (a b x1 x2 x3 : K)
    (hS3 : S3eval a b x1 x2 x3 ≠ 0) :
    (S4Poly a b x1 x2 x3).natDegree = 4 := by
  have hc4 : (S4Poly a b x1 x2 x3).coeff 4 ≠ 0 := by
    rw [S4Poly_coeff_four]
    exact pow_ne_zero 2 hS3
  exact le_antisymm (S4Poly_natDegree_le_four a b x1 x2 x3)
    (Polynomial.le_natDegree_of_ne_zero hc4)

/-- Scalar Semaev `S_5(x1, x2, x3, x4, x5)` defined as the `(4, 2)` Sylvester resultant of
`S4Poly(x1, x2, x3)` and `S3Poly(x4, x5)`. -/
noncomputable def S5eval {R : Type*} [CommRing R] (a b x1 x2 x3 x4 x5 : R) : R :=
  sylvRes (S4Poly a b x1 x2 x3) (S3Poly a b x4 x5) 4 2

/-- One-step `S_5` common-root iff over an algebraically closed field `K`, under the
explicit degree-preservation hypotheses `S3eval a b x1 x2 x3 ≠ 0` and `x4 ≠ x5`. -/
theorem S5_eq_zero_iff_common_root {K : Type*} [Field K] [IsAlgClosed K]
    (a b x1 x2 x3 x4 x5 : K)
    (hS123 : S3eval a b x1 x2 x3 ≠ 0) (h45 : x4 ≠ x5) :
    S5eval a b x1 x2 x3 x4 x5 = 0 ↔
      ∃ t : K, S4eval a b x1 x2 x3 t = 0 ∧ S3eval a b x4 x5 t = 0 := by
  unfold S5eval
  rw [sylvRes_eq_zero_iff_exists_common_root (S4Poly a b x1 x2 x3) (S3Poly a b x4 x5) 4 2
    (S4Poly_natDegree_eq_four a b x1 x2 x3 hS123) (S3Poly_natDegree_eq_two a b x4 x5 h45)
    (by decide) (by decide)]
  simp only [S4Poly_eval, S3Poly_eval]

/-- Full two-step `S_5` common-root chain iff over an algebraically closed field `K`, under
the explicit coordinate and degree-preservation hypotheses `x1 ≠ x2`, `x4 ≠ x5`,
`S3eval a b x1 x2 x3 ≠ 0`, and `S3eval a b x3 x4 x5 ≠ 0`. -/
theorem S5_eq_zero_iff_common_root_chain {K : Type*} [Field K] [IsAlgClosed K]
    (a b x1 x2 x3 x4 x5 : K)
    (h12 : x1 ≠ x2) (h45 : x4 ≠ x5)
    (hS123 : S3eval a b x1 x2 x3 ≠ 0) (hS345 : S3eval a b x3 x4 x5 ≠ 0) :
    S5eval a b x1 x2 x3 x4 x5 = 0 ↔
      ∃ s t : K,
        S3eval a b x1 x2 s = 0 ∧ S3eval a b x3 t s = 0 ∧ S3eval a b x4 x5 t = 0 := by
  rw [S5_eq_zero_iff_common_root a b x1 x2 x3 x4 x5 hS123 h45]
  constructor
  · rintro ⟨t, hS4, hS3t⟩
    have h3t : x3 ≠ t := by
      intro heq
      subst heq
      have hsym : S3eval a b x4 x5 x3 = S3eval a b x3 x4 x5 := by
        rw [S3eval_symm_xz, S3eval_symm_yz]
      rw [hsym] at hS3t
      exact hS345 hS3t
    obtain ⟨s, hs1, hs2⟩ := (S4_eq_zero_iff_common_root a b x1 x2 x3 t h12 h3t).mp hS4
    exact ⟨s, t, hs1, hs2, hS3t⟩
  · rintro ⟨s, t, hs1, hs2, hS3t⟩
    have h3t : x3 ≠ t := by
      intro heq
      subst heq
      have hsym : S3eval a b x4 x5 x3 = S3eval a b x3 x4 x5 := by
        rw [S3eval_symm_xz, S3eval_symm_yz]
      rw [hsym] at hS3t
      exact hS345 hS3t
    exact ⟨t, (S4_eq_zero_iff_common_root a b x1 x2 x3 t h12 h3t).mpr ⟨s, hs1, hs2⟩, hS3t⟩

end SemaevChain

/-! ## Section 3: Affine short-Weierstrass point-sum / signed-sum bridge -/

section AffineBridge

/-- Generic short Weierstrass curve `y^2 = x^3 + a x + b`. -/
def shortCurve (R : Type*) [CommRing R] (a b : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

/-- Signed point helper: `true ↦ P`, `false ↦ -P`. -/
def signedPt {G : Type*} [AddCommGroup G] (s : Bool) (P : G) : G :=
  if s then P else -P

@[simp] private lemma signedPt_true {G : Type*} [AddCommGroup G] (P : G) :
    signedPt true P = P := rfl

@[simp] private lemma signedPt_false {G : Type*} [AddCommGroup G] (P : G) :
    signedPt false P = -P := rfl

private lemma shortCurve_equation_iff {F : Type*} [Field F] (a b x y : F) :
    Affine.Equation (shortCurve F a b) x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [Affine.equation_iff]
  simp [shortCurve]

private lemma shortCurve_negY {F : Type*} [Field F] (a b x y : F) :
    Affine.negY (shortCurve F a b) x y = -y := by
  simp [shortCurve, Affine.negY]

/-- Master chord factorization of `S_3`: for two points `(x1, y1)`, `(x2, y2)` on
`y^2 = x^3 + a x + b` with `x1 ≠ x2`,
`S_3(a, b, x1, x2, z) = (x1 - x2)^2 * (z - x(P1 + P2)) * (z - x(P1 - P2))`. -/
theorem S3eval_factor_addX {F : Type*} [Field F] [DecidableEq F]
    (a b x1 y1 x2 y2 z : F)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hx : x1 ≠ x2) :
    let W := shortCurve F a b
    S3eval a b x1 x2 z =
      (x1 - x2) ^ 2 *
        (z - Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 y2)) *
        (z - Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 (-y2))) := by
  intro W
  have hx' : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have hs1 : Affine.slope W x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) :=
    Affine.slope_of_X_ne hx
  have hs2 : Affine.slope W x1 x2 y1 (-y2) = (y1 + y2) / (x1 - x2) := by
    rw [Affine.slope_of_X_ne hx]
    have : y1 - -y2 = y1 + y2 := by ring
    rw [this]
  rw [hs1, hs2]
  simp only [Affine.addX, W, shortCurve, zero_mul, add_zero, sub_zero, S3eval]
  field_simp [hx']
  have h1' : y1 ^ 4 = (x1 ^ 3 + a * x1 + b) ^ 2 := by
    calc y1 ^ 4 = (y1 ^ 2) ^ 2 := by ring
      _ = (x1 ^ 3 + a * x1 + b) ^ 2 := by rw [h1]
  have h2' : y2 ^ 4 = (x2 ^ 3 + a * x2 + b) ^ 2 := by
    calc y2 ^ 4 = (y2 ^ 2) ^ 2 := by ring
      _ = (x2 ^ 3 + a * x2 + b) ^ 2 := by rw [h2]
  ring_nf
  rw [h1', h2', h1, h2]
  ring

/-- Master tangent/doubling factorization of `S_3`: for a point `(x1, y1)` on
`y^2 = x^3 + a x + b` with `2 * y1 ≠ 0`,
`S_3(a, b, x1, x1, z) = -(4 * y1^2) * (z - x([2]P1))`. -/
theorem S3eval_factor_doubleX {F : Type*} [Field F] [DecidableEq F]
    (a b x1 y1 z : F)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hy : 2 * y1 ≠ 0) :
    let W := shortCurve F a b
    S3eval a b x1 x1 z =
      -(4 * y1 ^ 2) * (z - Affine.addX W x1 x1 (Affine.slope W x1 x1 y1 y1)) := by
  intro W
  have hy_neg : y1 ≠ Affine.negY W x1 y1 := by
    rw [shortCurve_negY]
    intro h
    apply hy
    linear_combination h
  have hs : Affine.slope W x1 x1 y1 y1 = (3 * x1 ^ 2 + a) / (2 * y1) := by
    rw [Affine.slope_of_Y_ne rfl hy_neg]
    simp [W, shortCurve, Affine.negY]
    ring
  rw [hs]
  simp only [Affine.addX, W, shortCurve, zero_mul, add_zero, sub_zero, S3eval]
  have h2ne : (2 : F) ≠ 0 := left_ne_zero_of_mul hy
  have hy1ne : y1 ≠ 0 := right_ne_zero_of_mul hy
  field_simp [h2ne, hy1ne]
  ring_nf
  rw [h1]
  ring

private lemma affine_point_eq_or_neg_of_x_eq {F : Type*} [Field F] [DecidableEq F]
    {a b x1 y1 x2 y2 : F}
    {h1 : Affine.Nonsingular (shortCurve F a b) x1 y1}
    {h2 : Affine.Nonsingular (shortCurve F a b) x2 y2}
    (hx : x1 = x2) :
    Affine.Point.some x1 y1 h1 = Affine.Point.some x2 y2 h2 ∨
      Affine.Point.some x1 y1 h1 = -Affine.Point.some x2 y2 h2 := by
  subst hx
  have heq1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b := (shortCurve_equation_iff a b x1 y1).mp h1.1
  have heq2 : y2 ^ 2 = x1 ^ 3 + a * x1 + b := (shortCurve_equation_iff a b x1 y2).mp h2.1
  have hdiff : (y1 - y2) * (y1 + y2) = 0 := by linear_combination heq1 - heq2
  rcases mul_eq_zero.mp hdiff with hminus | hplus
  · left
    have hy : y1 = y2 := sub_eq_zero.mp hminus
    subst hy; rfl
  · right
    have hy : y1 = -y2 := by linear_combination hplus
    rw [Affine.Point.neg_some, Affine.Point.some.injEq]
    exact ⟨rfl, by simp [shortCurve, hy]⟩

private lemma affine_point_x_eq_of_eq_or_neg {F : Type*} [Field F] [DecidableEq F]
    {a b x1 y1 x2 y2 : F}
    {h1 : Affine.Nonsingular (shortCurve F a b) x1 y1}
    {h2 : Affine.Nonsingular (shortCurve F a b) x2 y2}
    (h : Affine.Point.some x1 y1 h1 = Affine.Point.some x2 y2 h2 ∨
      Affine.Point.some x1 y1 h1 = -Affine.Point.some x2 y2 h2) :
    x1 = x2 := by
  rcases h with h | h
  · exact (Affine.Point.some.inj h).1
  · rw [Affine.Point.neg_some] at h
    exact (Affine.Point.some.inj h).1

/-- Exact affine signed-sum bridge to `S_3` (distinct x-coordinates): for three affine points
`P1 = (x1, y1)`, `P2 = (x2, y2)`, `P3 = (x3, y3)` on `shortCurve F a b` with `x1 ≠ x2`,
`S_3(a, b, x1, x2, x3) = 0` iff `P1 + (±P2) + (±P3) = 0` in the affine elliptic curve group. -/
theorem S3eval_eq_zero_iff_signed_sum_points {F : Type*} [Field F] [DecidableEq F]
    {a b x1 y1 x2 y2 x3 y3 : F}
    (h1 : Affine.Nonsingular (shortCurve F a b) x1 y1)
    (h2 : Affine.Nonsingular (shortCurve F a b) x2 y2)
    (h3 : Affine.Nonsingular (shortCurve F a b) x3 y3)
    (hx : x1 ≠ x2) :
    let P1 : Affine.Point (shortCurve F a b) := Affine.Point.some x1 y1 h1
    let P2 : Affine.Point (shortCurve F a b) := Affine.Point.some x2 y2 h2
    let P3 : Affine.Point (shortCurve F a b) := Affine.Point.some x3 y3 h3
    S3eval a b x1 x2 x3 = 0 ↔
      ∃ s2 s3 : Bool, P1 + signedPt s2 P2 + signedPt s3 P3 = 0 := by
  intro P1 P2 P3
  let W := shortCurve F a b
  have heq1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b := (shortCurve_equation_iff a b x1 y1).mp h1.1
  have heq2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b := (shortCurve_equation_iff a b x2 y2).mp h2.1
  have hfac := S3eval_factor_addX a b x1 y1 x2 y2 x3 heq1 heq2 hx
  have hne : (x1 - x2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
  have hnot_opp1 : ¬ (x1 = x2 ∧ y1 = Affine.negY W x2 y2) := fun h => hx h.1
  have hnot_opp2 : ¬ (x1 = x2 ∧ y1 = Affine.negY W x2 (-y2)) := fun h => hx h.1
  have hP12_pos : P1 + P2 = Affine.Point.some
      (Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 y2))
      (Affine.addY W x1 x2 y1 (Affine.slope W x1 x2 y1 y2))
      (Affine.nonsingular_add h1 h2 hnot_opp1) :=
    Affine.Point.add_some hnot_opp1
  have hneg2_ns : Affine.Nonsingular W x2 (-y2) := by
    have hneg := (Affine.nonsingular_neg (W' := W) (x := x2) (y := y2)).mpr h2
    simpa [W, shortCurve] using hneg
  have hnegP2 : -P2 = Affine.Point.some x2 (-y2) hneg2_ns := by
    dsimp only [P2]
    rw [Affine.Point.neg_some, Affine.Point.some.injEq]
    exact ⟨rfl, by simp [shortCurve]⟩
  have hP12_neg : P1 + (-P2) = Affine.Point.some
      (Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 (-y2)))
      (Affine.addY W x1 x2 y1 (Affine.slope W x1 x2 y1 (-y2)))
      (Affine.nonsingular_add h1 hneg2_ns hnot_opp2) := by
    rw [hnegP2]
    exact Affine.Point.add_some hnot_opp2
  constructor
  · intro hS3
    rw [hfac] at hS3
    have hprod0 : (x3 - Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 y2)) *
        (x3 - Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 (-y2))) = 0 := by
      have hmul : (x1 - x2) ^ 2 *
          ((x3 - Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 y2)) *
           (x3 - Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 (-y2)))) = 0 := by
        simpa [mul_assoc] using hS3
      exact (mul_eq_zero.mp hmul).resolve_left hne
    rcases mul_eq_zero.mp hprod0 with hpos | hneg
    · have hx3 : Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 y2) = x3 :=
        (sub_eq_zero.mp hpos).symm
      rcases affine_point_eq_or_neg_of_x_eq
          (h1 := Affine.nonsingular_add h1 h2 hnot_opp1) (h2 := h3) hx3 with hEq | hNeg
      · refine ⟨true, false, ?_⟩
        simp only [signedPt_true, signedPt_false]
        rw [hP12_pos, hEq, add_neg_cancel]
      · refine ⟨true, true, ?_⟩
        simp only [signedPt_true]
        rw [hP12_pos, hNeg, neg_add_cancel]
    · have hx3 : Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 (-y2)) = x3 :=
        (sub_eq_zero.mp hneg).symm
      rcases affine_point_eq_or_neg_of_x_eq
          (h1 := Affine.nonsingular_add h1 hneg2_ns hnot_opp2)
          (h2 := h3) hx3 with hEq | hNeg
      · refine ⟨false, false, ?_⟩
        simp only [signedPt_false]
        rw [hP12_neg, hEq, add_neg_cancel]
      · refine ⟨false, true, ?_⟩
        simp only [signedPt_false, signedPt_true]
        rw [hP12_neg, hNeg, neg_add_cancel]
  · rintro ⟨s2, s3, hsum⟩
    rw [hfac]
    cases s2
    · simp only [signedPt_false] at hsum
      have hrel : P1 + -P2 = P3 ∨ P1 + -P2 = -P3 := by
        cases s3
        · left; simp only [signedPt_false] at hsum
          exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hsum)
        · right; simp only [signedPt_true] at hsum
          exact eq_neg_of_add_eq_zero_left hsum
      rw [hP12_neg] at hrel
      have hx_eq : Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 (-y2)) = x3 :=
        affine_point_x_eq_of_eq_or_neg hrel
      rw [hx_eq, sub_self, mul_zero]
    · simp only [signedPt_true] at hsum
      have hrel : P1 + P2 = P3 ∨ P1 + P2 = -P3 := by
        cases s3
        · left; simp only [signedPt_false] at hsum
          exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hsum)
        · right; simp only [signedPt_true] at hsum
          exact eq_neg_of_add_eq_zero_left hsum
      rw [hP12_pos] at hrel
      have hx_eq : Affine.addX W x1 x2 (Affine.slope W x1 x2 y1 y2) = x3 :=
        affine_point_x_eq_of_eq_or_neg hrel
      rw [hx_eq, sub_self, mul_zero, zero_mul]

/-- Exact affine signed-sum bridge to `S_3` (doubling case `P1 = P2`, `2 * y1 ≠ 0`):
`S_3(a, b, x1, x1, x3) = 0` iff `P1 + P1 + (±P3) = 0`. -/
theorem S3eval_eq_zero_iff_signed_double_points {F : Type*} [Field F] [DecidableEq F]
    {a b x1 y1 x3 y3 : F}
    (h1 : Affine.Nonsingular (shortCurve F a b) x1 y1)
    (h3 : Affine.Nonsingular (shortCurve F a b) x3 y3)
    (hy : 2 * y1 ≠ 0) :
    let P1 : Affine.Point (shortCurve F a b) := Affine.Point.some x1 y1 h1
    let P3 : Affine.Point (shortCurve F a b) := Affine.Point.some x3 y3 h3
    S3eval a b x1 x1 x3 = 0 ↔
      ∃ s3 : Bool, P1 + P1 + signedPt s3 P3 = 0 := by
  intro P1 P3
  let W := shortCurve F a b
  have heq1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b := (shortCurve_equation_iff a b x1 y1).mp h1.1
  have hfac := S3eval_factor_doubleX a b x1 y1 x3 heq1 hy
  have h4y_ne : -(4 * y1 ^ 2) ≠ 0 := by
    have : (2 * y1) ^ 2 = 4 * y1 ^ 2 := by ring
    rw [neg_ne_zero, ← this]
    exact pow_ne_zero 2 hy
  have hnot_opp : ¬ (x1 = x1 ∧ y1 = Affine.negY W x1 y1) := by
    intro h
    rw [shortCurve_negY] at h
    apply hy
    linear_combination h.2
  have hP11 : P1 + P1 = Affine.Point.some
      (Affine.addX W x1 x1 (Affine.slope W x1 x1 y1 y1))
      (Affine.addY W x1 x1 y1 (Affine.slope W x1 x1 y1 y1))
      (Affine.nonsingular_add h1 h1 hnot_opp) :=
    Affine.Point.add_some hnot_opp
  constructor
  · intro hS3
    rw [hfac] at hS3
    have hx3 : Affine.addX W x1 x1 (Affine.slope W x1 x1 y1 y1) = x3 :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hS3).resolve_left h4y_ne)).symm
    rcases affine_point_eq_or_neg_of_x_eq
        (h1 := Affine.nonsingular_add h1 h1 hnot_opp) (h2 := h3) hx3 with hEq | hNeg
    · refine ⟨false, ?_⟩
      simp only [signedPt_false]
      rw [hP11, hEq, add_neg_cancel]
    · refine ⟨true, ?_⟩
      simp only [signedPt_true]
      rw [hP11, hNeg, neg_add_cancel]
  · rintro ⟨s3, hsum⟩
    rw [hfac]
    have hrel : P1 + P1 = P3 ∨ P1 + P1 = -P3 := by
      cases s3
      · left; simp only [signedPt_false] at hsum
        exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hsum)
      · right; simp only [signedPt_true] at hsum
        exact eq_neg_of_add_eq_zero_left hsum
    rw [hP11] at hrel
    have hx_eq : Affine.addX W x1 x1 (Affine.slope W x1 x1 y1 y1) = x3 :=
      affine_point_x_eq_of_eq_or_neg hrel
    rw [hx_eq, sub_self, mul_zero]

/-- Over an algebraically closed field `K` and a nonsingular short Weierstrass curve
`shortCurve K a b`, every `x : K` lifts to an affine point `(x, y)` on the curve. -/
theorem exists_affine_point_of_x {K : Type*} [Field K] [IsAlgClosed K]
    (a b : K) (hΔ : (shortCurve K a b).Δ ≠ 0) (x : K) :
    ∃ y : K, Affine.Nonsingular (shortCurve K a b) x y := by
  let p : K[X] := X ^ 2 - C (x ^ 3 + a * x + b)
  have hnat : p.natDegree = 2 := natDegree_X_pow_sub_C (a := x ^ 3 + a * x + b)
  have hdeg : p.degree ≠ 0 := by
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root p hdeg
  have hy_eq : y ^ 2 = x ^ 3 + a * x + b := by
    have : p.eval y = 0 := Polynomial.IsRoot.def.mp hy
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at this
    exact sub_eq_zero.mp this
  refine ⟨y, (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp ?_⟩
  exact (shortCurve_equation_iff a b x y).mpr hy_eq

/-- Signed-sum `iff` criterion for `S_3` over an algebraically closed field `K`:
for `x1 ≠ x2` on a nonsingular curve `shortCurve K a b`, `S_3(a, b, x1, x2, x3) = 0` iff
there exist affine points `P1, P2, P3` above `x1, x2, x3` with a signed sum relation
`P1 + (±P2) + (±P3) = 0`. -/
theorem S3_eq_zero_iff_exists_signed_sum_algClosed {K : Type*} [Field K] [DecidableEq K]
    [IsAlgClosed K] (a b : K) (hΔ : (shortCurve K a b).Δ ≠ 0)
    (x1 x2 x3 : K) (h12 : x1 ≠ x2) :
    S3eval a b x1 x2 x3 = 0 ↔
      ∃ (y1 y2 y3 : K)
        (h1 : Affine.Nonsingular (shortCurve K a b) x1 y1)
        (h2 : Affine.Nonsingular (shortCurve K a b) x2 y2)
        (h3 : Affine.Nonsingular (shortCurve K a b) x3 y3)
        (s2 s3 : Bool),
        Affine.Point.some x1 y1 h1 +
          signedPt s2 (Affine.Point.some x2 y2 h2) +
          signedPt s3 (Affine.Point.some x3 y3 h3) = 0 := by
  constructor
  · intro hS3
    obtain ⟨y1, h1⟩ := exists_affine_point_of_x a b hΔ x1
    obtain ⟨y2, h2⟩ := exists_affine_point_of_x a b hΔ x2
    obtain ⟨y3, h3⟩ := exists_affine_point_of_x a b hΔ x3
    obtain ⟨s2, s3, hsum⟩ := (S3eval_eq_zero_iff_signed_sum_points h1 h2 h3 h12).mp hS3
    exact ⟨y1, y2, y3, h1, h2, h3, s2, s3, hsum⟩
  · rintro ⟨y1, y2, y3, h1, h2, h3, s2, s3, hsum⟩
    exact (S3eval_eq_zero_iff_signed_sum_points h1 h2 h3 h12).mpr ⟨s2, s3, hsum⟩

private lemma signedPt_elim {G : Type*} [AddCommGroup G] (A B C Q : G)
    (e1 e2 sC : Bool)
    (h1 : A + signedPt e1 Q = 0)
    (h2 : B + signedPt sC C + signedPt e2 Q = 0) :
    ∃ sB sC' : Bool, A + signedPt sB B + signedPt sC' C = 0 := by
  cases e1 <;> cases e2
  · refine ⟨false, !sC, ?_⟩
    simp only [signedPt_false] at h1 h2 ⊢
    cases sC <;> simp only [Bool.not_false, Bool.not_true, signedPt_true, signedPt_false] at h2 ⊢
    · have hA : A = Q := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h1)
      have hB : B + -C = Q := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h2)
      calc A + -B + C = Q + (-B + C) := by rw [hA]; abel
        _ = (B + -C) + (-B + C) := by rw [hB]
        _ = 0 := by abel
    · have hA : A = Q := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h1)
      have hB : B + C = Q := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h2)
      calc A + -B + -C = Q + (-B + -C) := by rw [hA]; abel
        _ = (B + C) + (-B + -C) := by rw [hB]
        _ = 0 := by abel
  · refine ⟨true, sC, ?_⟩
    simp only [signedPt_false, signedPt_true] at h1 h2 ⊢
    have hc := congrArg₂ (· + ·) h1 h2
    calc A + B + signedPt sC C = (A + -Q) + (B + signedPt sC C + Q) := by abel
      _ = 0 + 0 := hc
      _ = 0 := add_zero 0
  · refine ⟨true, sC, ?_⟩
    simp only [signedPt_false, signedPt_true] at h1 h2 ⊢
    have hc := congrArg₂ (· + ·) h1 h2
    calc A + B + signedPt sC C = (A + Q) + (B + signedPt sC C + -Q) := by abel
      _ = 0 + 0 := hc
      _ = 0 := add_zero 0
  · refine ⟨false, !sC, ?_⟩
    simp only [signedPt_true, signedPt_false] at h1 h2 ⊢
    cases sC <;> simp only [Bool.not_false, Bool.not_true, signedPt_true, signedPt_false] at h2 ⊢
    · have hA : A = -Q := eq_neg_of_add_eq_zero_left h1
      have hB : B + -C = -Q := eq_neg_of_add_eq_zero_left h2
      calc A + -B + C = -Q + (-B + C) := by rw [hA]; abel
        _ = (B + -C) + (-B + C) := by rw [hB]
        _ = 0 := by abel
    · have hA : A = -Q := eq_neg_of_add_eq_zero_left h1
      have hB : B + C = -Q := eq_neg_of_add_eq_zero_left h2
      calc A + -B + -C = -Q + (-B + -C) := by rw [hA]; abel
        _ = (B + C) + (-B + -C) := by rw [hB]
        _ = 0 := by abel

/-- Four-point signed-sum implication from `S_4 = 0` over an algebraically closed field `K`:
combining `S4_eq_zero_iff_common_root` with the `S_3` affine signed-sum bridge. -/
theorem S4_eq_zero_imp_exists_signed_sum_algClosed {K : Type*} [Field K] [DecidableEq K]
    [IsAlgClosed K] (a b : K) (hΔ : (shortCurve K a b).Δ ≠ 0)
    (x1 x2 x3 x4 : K) (h12 : x1 ≠ x2) (h34 : x3 ≠ x4)
    (hS4 : S4eval a b x1 x2 x3 x4 = 0) :
    ∃ (y1 y2 y3 y4 : K)
      (h1 : Affine.Nonsingular (shortCurve K a b) x1 y1)
      (h2 : Affine.Nonsingular (shortCurve K a b) x2 y2)
      (h3 : Affine.Nonsingular (shortCurve K a b) x3 y3)
      (h4 : Affine.Nonsingular (shortCurve K a b) x4 y4)
      (s2 s3 s4 : Bool),
      Affine.Point.some x1 y1 h1 +
        signedPt s2 (Affine.Point.some x2 y2 h2) +
        signedPt s3 (Affine.Point.some x3 y3 h3) +
        signedPt s4 (Affine.Point.some x4 y4 h4) = 0 := by
  obtain ⟨t, hS3_12, hS3_34⟩ := (S4_eq_zero_iff_common_root a b x1 x2 x3 x4 h12 h34).mp hS4
  obtain ⟨y1, h1⟩ := exists_affine_point_of_x a b hΔ x1
  obtain ⟨y2, h2⟩ := exists_affine_point_of_x a b hΔ x2
  obtain ⟨y3, h3⟩ := exists_affine_point_of_x a b hΔ x3
  obtain ⟨y4, h4⟩ := exists_affine_point_of_x a b hΔ x4
  obtain ⟨yt, ht⟩ := exists_affine_point_of_x a b hΔ t
  let P1 : Affine.Point (shortCurve K a b) := Affine.Point.some x1 y1 h1
  let P2 : Affine.Point (shortCurve K a b) := Affine.Point.some x2 y2 h2
  let P3 : Affine.Point (shortCurve K a b) := Affine.Point.some x3 y3 h3
  let P4 : Affine.Point (shortCurve K a b) := Affine.Point.some x4 y4 h4
  let Q : Affine.Point (shortCurve K a b) := Affine.Point.some t yt ht
  obtain ⟨s2, st1, hsum1⟩ := (S3eval_eq_zero_iff_signed_sum_points h1 h2 ht h12).mp hS3_12
  obtain ⟨s4', st2, hsum2⟩ := (S3eval_eq_zero_iff_signed_sum_points h3 h4 ht h34).mp hS3_34
  obtain ⟨s3, s4, hfin⟩ := signedPt_elim (P1 + signedPt s2 P2) P3 P4 Q st1 st2 s4' hsum1 hsum2
  exact ⟨y1, y2, y3, y4, h1, h2, h3, h4, s2, s3, s4, hfin⟩

/-- Converse four-point signed-sum bridge over ANY field `F`: if four affine points satisfy
`P1 + s2*P2 + s3*P3 + s4*P4 = 0` with `x1 ≠ x2`, `x3 ≠ x4` and affine partial sum
`P1 + s2*P2 = some t yt ht`, then `S4eval a b x1 x2 x3 x4 = 0`. -/
theorem S4_eq_zero_of_signed_sum_with_affine_mid {F : Type*} [Field F] [DecidableEq F]
    {a b x1 y1 x2 y2 x3 y3 x4 y4 t yt : F}
    (h1 : Affine.Nonsingular (shortCurve F a b) x1 y1)
    (h2 : Affine.Nonsingular (shortCurve F a b) x2 y2)
    (h3 : Affine.Nonsingular (shortCurve F a b) x3 y3)
    (h4 : Affine.Nonsingular (shortCurve F a b) x4 y4)
    (ht : Affine.Nonsingular (shortCurve F a b) t yt)
    (h12 : x1 ≠ x2) (h34 : x3 ≠ x4) (s2 s3 s4 : Bool)
    (hmid : Affine.Point.some x1 y1 h1 + signedPt s2 (Affine.Point.some x2 y2 h2) =
      Affine.Point.some t yt ht)
    (hsum : Affine.Point.some x1 y1 h1 + signedPt s2 (Affine.Point.some x2 y2 h2) +
      signedPt s3 (Affine.Point.some x3 y3 h3) + signedPt s4 (Affine.Point.some x4 y4 h4) = 0) :
    S4eval a b x1 x2 x3 x4 = 0 := by
  let P1 : Affine.Point (shortCurve F a b) := Affine.Point.some x1 y1 h1
  let P2 : Affine.Point (shortCurve F a b) := Affine.Point.some x2 y2 h2
  let P3 : Affine.Point (shortCurve F a b) := Affine.Point.some x3 y3 h3
  let P4 : Affine.Point (shortCurve F a b) := Affine.Point.some x4 y4 h4
  let Q : Affine.Point (shortCurve F a b) := Affine.Point.some t yt ht
  have hS3_12 : S3eval a b x1 x2 t = 0 := by
    refine (S3eval_eq_zero_iff_signed_sum_points h1 h2 ht h12).mpr ⟨s2, false, ?_⟩
    simp only [signedPt_false]
    rw [hmid, add_neg_cancel]
  have hS3_34 : S3eval a b x3 x4 t = 0 := by
    rw [hmid] at hsum
    cases s3
    · refine (S3eval_eq_zero_iff_signed_sum_points h3 h4 ht h34).mpr ⟨!s4, false, ?_⟩
      simp only [signedPt_false] at hsum ⊢
      cases s4 <;> simp only [Bool.not_false, Bool.not_true, signedPt_true, signedPt_false] at hsum ⊢
      · have hneg := congrArg Neg.neg hsum; rw [neg_zero] at hneg
        calc P3 + P4 + -Q = -(Q + -P3 + -P4) := by abel
          _ = 0 := hneg
      · have hneg := congrArg Neg.neg hsum; rw [neg_zero] at hneg
        calc P3 + -P4 + -Q = -(Q + -P3 + P4) := by abel
          _ = 0 := hneg
    · refine (S3eval_eq_zero_iff_signed_sum_points h3 h4 ht h34).mpr ⟨s4, true, ?_⟩
      simp only [signedPt_true] at hsum ⊢
      calc P3 + signedPt s4 P4 + Q = Q + P3 + signedPt s4 P4 := by abel
        _ = 0 := hsum
  unfold S4eval
  exact sylvRes_eq_zero_of_common_root (S3Poly a b x1 x2) (S3Poly a b x3 x4) 2 2
    (S3Poly_natDegree_eq_two a b x1 x2 h12).le (S3Poly_natDegree_eq_two a b x3 x4 h34).le
    (by decide) (by rw [S3Poly_eval]; exact hS3_12) (by rw [S3Poly_eval]; exact hS3_34)

/-- Five-point signed-sum implication from `S_5 = 0` over an algebraically closed field `K`:
combining `S5_eq_zero_iff_common_root_chain` with the `S_3` affine signed-sum bridge. -/
theorem S5_eq_zero_imp_exists_signed_sum_algClosed {K : Type*} [Field K] [DecidableEq K]
    [IsAlgClosed K] (a b : K) (hΔ : (shortCurve K a b).Δ ≠ 0)
    (x1 x2 x3 x4 x5 : K)
    (h12 : x1 ≠ x2) (h45 : x4 ≠ x5)
    (hS123 : S3eval a b x1 x2 x3 ≠ 0) (hS345 : S3eval a b x3 x4 x5 ≠ 0)
    (hS5 : S5eval a b x1 x2 x3 x4 x5 = 0) :
    ∃ (y1 y2 y3 y4 y5 : K)
      (h1 : Affine.Nonsingular (shortCurve K a b) x1 y1)
      (h2 : Affine.Nonsingular (shortCurve K a b) x2 y2)
      (h3 : Affine.Nonsingular (shortCurve K a b) x3 y3)
      (h4 : Affine.Nonsingular (shortCurve K a b) x4 y4)
      (h5 : Affine.Nonsingular (shortCurve K a b) x5 y5)
      (s2 s3 s4 s5 : Bool),
      Affine.Point.some x1 y1 h1 +
        signedPt s2 (Affine.Point.some x2 y2 h2) +
        signedPt s3 (Affine.Point.some x3 y3 h3) +
        signedPt s4 (Affine.Point.some x4 y4 h4) +
        signedPt s5 (Affine.Point.some x5 y5 h5) = 0 := by
  obtain ⟨s, t, hS3_12, hS3_3t, hS3_45⟩ :=
    (S5_eq_zero_iff_common_root_chain a b x1 x2 x3 x4 x5 h12 h45 hS123 hS345).mp hS5
  have h3t : x3 ≠ t := by
    intro heq; subst heq
    have hsym : S3eval a b x4 x5 x3 = S3eval a b x3 x4 x5 := by
      rw [S3eval_symm_xz, S3eval_symm_yz]
    rw [hsym] at hS3_45
    exact hS345 hS3_45
  obtain ⟨y1, h1⟩ := exists_affine_point_of_x a b hΔ x1
  obtain ⟨y2, h2⟩ := exists_affine_point_of_x a b hΔ x2
  obtain ⟨y3, h3⟩ := exists_affine_point_of_x a b hΔ x3
  obtain ⟨y4, h4⟩ := exists_affine_point_of_x a b hΔ x4
  obtain ⟨y5, h5⟩ := exists_affine_point_of_x a b hΔ x5
  obtain ⟨ys, hs⟩ := exists_affine_point_of_x a b hΔ s
  obtain ⟨yt, ht⟩ := exists_affine_point_of_x a b hΔ t
  let P1 : Affine.Point (shortCurve K a b) := Affine.Point.some x1 y1 h1
  let P2 : Affine.Point (shortCurve K a b) := Affine.Point.some x2 y2 h2
  let P3 : Affine.Point (shortCurve K a b) := Affine.Point.some x3 y3 h3
  let P4 : Affine.Point (shortCurve K a b) := Affine.Point.some x4 y4 h4
  let P5 : Affine.Point (shortCurve K a b) := Affine.Point.some x5 y5 h5
  let Qs : Affine.Point (shortCurve K a b) := Affine.Point.some s ys hs
  let Qt : Affine.Point (shortCurve K a b) := Affine.Point.some t yt ht
  obtain ⟨s2, es1, hsum1⟩ := (S3eval_eq_zero_iff_signed_sum_points h1 h2 hs h12).mp hS3_12
  obtain ⟨et1, es2, hsum2⟩ := (S3eval_eq_zero_iff_signed_sum_points h3 ht hs h3t).mp hS3_3t
  obtain ⟨s5', et2, hsum3⟩ := (S3eval_eq_zero_iff_signed_sum_points h4 h5 ht h45).mp hS3_45
  obtain ⟨σ3, σt, h123⟩ := signedPt_elim (P1 + signedPt s2 P2) P3 Qt Qs es1 es2 et1 hsum1 hsum2
  obtain ⟨s4, s5, hfin⟩ :=
    signedPt_elim (P1 + signedPt s2 P2 + signedPt σ3 P3) P4 P5 Qt σt et2 s5' h123 hsum3
  exact ⟨y1, y2, y3, y4, y5, h1, h2, h3, h4, h5, s2, σ3, s4, s5, hfin⟩

/-- Converse five-point signed-sum bridge over ANY field `F`: if five affine points satisfy
`P1 + s2*P2 + s3*P3 + s4*P4 + s5*P5 = 0` with `x1 ≠ x2`, `x4 ≠ x5`, affine partial sums
`P1 + s2*P2 = some s ys hs` and `s4*P4 + s5*P5 = some t yt ht` with `x3 ≠ t`, then
`S5eval a b x1 x2 x3 x4 x5 = 0`. -/
theorem S5_eq_zero_of_signed_sum_with_affine_mids {F : Type*} [Field F] [DecidableEq F]
    {a b x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 s ys t yt : F}
    (h1 : Affine.Nonsingular (shortCurve F a b) x1 y1)
    (h2 : Affine.Nonsingular (shortCurve F a b) x2 y2)
    (h3 : Affine.Nonsingular (shortCurve F a b) x3 y3)
    (h4 : Affine.Nonsingular (shortCurve F a b) x4 y4)
    (h5 : Affine.Nonsingular (shortCurve F a b) x5 y5)
    (hs : Affine.Nonsingular (shortCurve F a b) s ys)
    (ht : Affine.Nonsingular (shortCurve F a b) t yt)
    (h12 : x1 ≠ x2) (h3t : x3 ≠ t) (h45 : x4 ≠ x5) (s2 s3 s4 s5 : Bool)
    (hmid12 : Affine.Point.some x1 y1 h1 + signedPt s2 (Affine.Point.some x2 y2 h2) =
      Affine.Point.some s ys hs)
    (hmid45 : signedPt s4 (Affine.Point.some x4 y4 h4) +
      signedPt s5 (Affine.Point.some x5 y5 h5) = Affine.Point.some t yt ht)
    (hsum : Affine.Point.some x1 y1 h1 + signedPt s2 (Affine.Point.some x2 y2 h2) +
      signedPt s3 (Affine.Point.some x3 y3 h3) + signedPt s4 (Affine.Point.some x4 y4 h4) +
      signedPt s5 (Affine.Point.some x5 y5 h5) = 0) :
    S5eval a b x1 x2 x3 x4 x5 = 0 := by
  let P1 : Affine.Point (shortCurve F a b) := Affine.Point.some x1 y1 h1
  let P2 : Affine.Point (shortCurve F a b) := Affine.Point.some x2 y2 h2
  let P3 : Affine.Point (shortCurve F a b) := Affine.Point.some x3 y3 h3
  let P4 : Affine.Point (shortCurve F a b) := Affine.Point.some x4 y4 h4
  let P5 : Affine.Point (shortCurve F a b) := Affine.Point.some x5 y5 h5
  let Qs : Affine.Point (shortCurve F a b) := Affine.Point.some s ys hs
  let Qt : Affine.Point (shortCurve F a b) := Affine.Point.some t yt ht
  have hS4_t : S4eval a b x1 x2 x3 t = 0 := by
    have h4sum : P1 + signedPt s2 P2 + signedPt s3 P3 + signedPt true Qt = 0 := by
      simp only [signedPt_true]
      calc P1 + signedPt s2 P2 + signedPt s3 P3 + Qt
          = P1 + signedPt s2 P2 + signedPt s3 P3 + (signedPt s4 P4 + signedPt s5 P5) := by
            rw [hmid45]
        _ = P1 + signedPt s2 P2 + signedPt s3 P3 + signedPt s4 P4 + signedPt s5 P5 := by abel
        _ = 0 := hsum
    exact S4_eq_zero_of_signed_sum_with_affine_mid h1 h2 h3 ht hs h12 h3t s2 s3 true hmid12 h4sum
  have hS3_45 : S3eval a b x4 x5 t = 0 := by
    cases s4
    · refine (S3eval_eq_zero_iff_signed_sum_points h4 h5 ht h45).mpr ⟨!s5, true, ?_⟩
      simp only [signedPt_false, signedPt_true] at hmid45 ⊢
      cases s5 <;> simp only [Bool.not_false, Bool.not_true, signedPt_true, signedPt_false] at hmid45 ⊢
      · calc P4 + P5 + Qt = P4 + P5 + (-P4 + -P5) := by rw [hmid45]
          _ = 0 := by abel
      · calc P4 + -P5 + Qt = P4 + -P5 + (-P4 + P5) := by rw [hmid45]
          _ = 0 := by abel
    · refine (S3eval_eq_zero_iff_signed_sum_points h4 h5 ht h45).mpr ⟨s5, false, ?_⟩
      simp only [signedPt_true, signedPt_false] at hmid45 ⊢
      rw [hmid45, add_neg_cancel]
  unfold S5eval
  exact sylvRes_eq_zero_of_common_root (S4Poly a b x1 x2 x3) (S3Poly a b x4 x5) 4 2
    (S4Poly_natDegree_le_four a b x1 x2 x3) (S3Poly_natDegree_eq_two a b x4 x5 h45).le
    (by decide) (by rw [S4Poly_eval]; exact hS4_t) (by rw [S3Poly_eval]; exact hS3_45)

end AffineBridge

end SemaevBridge

/-!
# Unconditional Signed-Sum Criterion for Degree-Normalized Semaev S5 Resultant

This standalone Lean 4 + Mathlib formalization proves the unconditional signed-sum
equivalence for the degree-normalized scalar S5 resultant

  `S5evalFixed a b x0 x1 x2 x3 x4 := Polynomial.resultant (S4poly a b x0 x1 x2) (S3poly a b x3 x4) 4 2`

on any short Weierstrass curve `shortCurve F a b : y^2 = x^3 + a*x + b` over any field `F`
with `(2 : F) ≠ 0`, with NO algebraically closed field assumption, NO distinct-coordinate
hypothesis, and NO global discriminant hypothesis (only individual point nonsingularity),
explicitly covering all repeated-coordinate and 2-torsion degeneracies including the
repeated-last-pair case `x3 = x4`.

Pure algebraic/geometric formalization; no algorithmic or sub-sqrt ECDLP claim is made.
-/

namespace S5Unconditional

open Polynomial Matrix WeierstrassCurve
open scoped BigOperators

/-! ## Section 1: Short Weierstrass curve, signed points, and projective linear factors -/

/-- Short Weierstrass curve `y^2 = x^3 + a*x + b` over a commutative ring `R`. -/
def shortCurve (R : Type*) [CommRing R] (a b : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, a, b⟩

/-- Sign selection on an additive group: `true ↦ P`, `false ↦ -P`. -/
def signedPt {G : Type*} [Neg G] (s : Bool) (P : G) : G :=
  if s then P else -P

@[simp] lemma signedPt_true {G : Type*} [Neg G] (P : G) : signedPt true P = P := rfl
@[simp] lemma signedPt_false {G : Type*} [Neg G] (P : G) : signedPt false P = -P := rfl

lemma neg_signedPt {G : Type*} [InvolutiveNeg G] (s : Bool) (P : G) :
    -signedPt s P = signedPt (!s) P := by
  cases s <;> simp [signedPt]

/-- Projective linear factor of an affine Weierstrass point: `1` for the point at infinity,
and `X - C x` for an affine point `(x, y)`. -/
noncomputable def ptFactor {F : Type*} [Field F] {a b : F} :
    Affine.Point (shortCurve F a b) → F[X]
  | .zero => 1
  | .some x _ _ => X - C x

@[simp] lemma ptFactor_zero {F : Type*} [Field F] {a b : F} :
    ptFactor (0 : Affine.Point (shortCurve F a b)) = 1 := rfl

lemma ptFactor_some {F : Type*} [Field F] {a b x y : F}
    (h : Affine.Nonsingular (shortCurve F a b) x y) :
    ptFactor (Affine.Point.some x y h) = X - C x := rfl

lemma ptFactor_neg {F : Type*} [Field F] {a b : F}
    (P : Affine.Point (shortCurve F a b)) :
    ptFactor (-P) = ptFactor P := by
  cases P with
  | zero =>
    change ptFactor (-(0 : Affine.Point (shortCurve F a b))) = ptFactor 0
    rw [Affine.Point.neg_zero]
  | some x y h =>
    rw [Affine.Point.neg_some]
    rfl

lemma ptFactor_natDegree_le {F : Type*} [Field F] {a b : F}
    (P : Affine.Point (shortCurve F a b)) :
    (ptFactor P).natDegree ≤ 1 := by
  cases P with
  | zero => simp [ptFactor]
  | some x y h =>
    rw [ptFactor_some]
    exact (Polynomial.natDegree_X_sub_C x).le

lemma ptFactor_coeff_one_eq_zero_iff {F : Type*} [Field F] {a b : F}
    (P : Affine.Point (shortCurve F a b)) :
    (ptFactor P).coeff 1 = 0 ↔ P = 0 := by
  cases P with
  | zero =>
    change (1 : F[X]).coeff 1 = 0 ↔ (0 : Affine.Point (shortCurve F a b)) = 0
    simp [Polynomial.coeff_one]
  | some x y h =>
    simp only [ptFactor, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C,
      Nat.one_ne_zero, ↓reduceIte, sub_zero, one_ne_zero, false_iff]
    intro h0
    change Affine.Point.some x y h = Affine.Point.zero at h0
    cases h0

/-! ## Section 2: Semaev S3, S4, and degree-normalized S5 definitions -/

/-- Univariate Semaev `S3` polynomial in `z` with parameters `(a, b, x0, x1)`. -/
noncomputable def S3poly {R : Type*} [CommRing R] (a b x0 x1 : R) : R[X] :=
  C ((x0 - x1) ^ 2) * X ^ 2
    - C (2 * ((x0 + x1) * (x0 * x1 + a) + 2 * b)) * X
    + C ((x0 * x1 - a) ^ 2 - 4 * b * (x0 + x1))

/-- Scalar evaluation of Semaev `S3`. -/
def S3eval {R : Type*} [CommRing R] (a b x0 x1 z : R) : R :=
  (x0 - x1) ^ 2 * z ^ 2
    - 2 * ((x0 + x1) * (x0 * x1 + a) + 2 * b) * z
    + ((x0 * x1 - a) ^ 2 - 4 * b * (x0 + x1))

lemma S3poly_eval {R : Type*} [CommRing R] (a b x0 x1 z : R) :
    (S3poly a b x0 x1).eval z = S3eval a b x0 x1 z := by
  simp [S3poly, S3eval]

lemma S3poly_coeff_zero {R : Type*} [CommRing R] (a b x0 x1 : R) :
    (S3poly a b x0 x1).coeff 0 = (x0 * x1 - a) ^ 2 - 4 * b * (x0 + x1) := by
  unfold S3poly
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero]
  simp [show (0 : ℕ) ≠ 2 by decide]

lemma S3poly_coeff_one {R : Type*} [CommRing R] (a b x0 x1 : R) :
    (S3poly a b x0 x1).coeff 1 = -(2 * ((x0 + x1) * (x0 * x1 + a) + 2 * b)) := by
  unfold S3poly
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_C]
  simp [show (1 : ℕ) ≠ 2 by decide]

lemma S3poly_coeff_two {R : Type*} [CommRing R] (a b x0 x1 : R) :
    (S3poly a b x0 x1).coeff 2 = (x0 - x1) ^ 2 := by
  unfold S3poly
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp [show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 0 by decide]

lemma S3poly_natDegree_le {R : Type*} [CommRing R] (a b x0 x1 : R) :
    (S3poly a b x0 x1).natDegree ≤ 2 := by
  unfold S3poly
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (by omega))
  · exact (Polynomial.natDegree_C _).le.trans (by omega)

/-- Univariate Semaev `S4` polynomial in `x3`, defined as the fixed-degree `(2, 2)`
Sylvester resultant eliminating the intermediate variable between `S3(x0, x1, Z)` and
`S3(x2, X, Z)`. -/
noncomputable def S4poly {R : Type*} [CommRing R] (a b x0 x1 x2 : R) : R[X] :=
  Polynomial.resultant ((S3poly a b x0 x1).map C) (S3poly (C a) (C b) (C x2) X) 2 2

/-- Degree-normalized scalar Semaev `S5` resultant: fixed-degree `(4, 2)` Sylvester
resultant of `S4poly a b x0 x1 x2` and `S3poly a b x3 x4`. -/
noncomputable def S5evalFixed {R : Type*} [CommRing R] (a b x0 x1 x2 x3 x4 : R) : R :=
  Polynomial.resultant (S4poly a b x0 x1 x2) (S3poly a b x3 x4) 4 2

/-- Symmetry of `S3` in the outer variable `X` and substituted value `u`:
evaluating `S3poly (C a) (C b) (C x2) X` at `Z = C u` recovers `S3poly a b u x2`. -/
lemma S3poly_eval_C_swap {R : Type*} [CommRing R] (a b x2 u : R) :
    (S3poly (C a) (C b) (C x2) X).eval (C u) = S3poly a b u x2 := by
  ext n
  simp only [S3poly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  have hpoly :
      (C x2 - X) ^ 2 * C u ^ 2 -
        C 2 * ((C x2 + X) * (C x2 * X + C a) + C 2 * C b) * C u +
        ((C x2 * X - C a) ^ 2 - C 4 * C b * (C x2 + X)) =
      C ((u - x2) ^ 2) * X ^ 2 -
        C (2 * ((u + x2) * (u * x2 + a) + 2 * b)) * X +
        C ((u * x2 - a) ^ 2 - 4 * b * (u + x2)) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [show (2 : R[X]) = C 2 from rfl, show (4 : R[X]) = C 4 from rfl] at *
  rw [hpoly]

/-! ## Section 3: Exact fixed-degree `(2, 2)` and `(4, 2)` Sylvester resultant formulas -/

private lemma natDegree_C_mul_X_sub_C_le {R : Type*} [CommRing R] (α u : R) :
    (C α * (X - C u)).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le Polynomial.natDegree_X_le ((Polynomial.natDegree_C u).le.trans (by omega)))

private lemma coeff_mul_add_of_natDegree_le {R : Type*} [CommRing R]
    {p q : R[X]} {d1 d2 : ℕ} (hp : p.natDegree ≤ d1) (hq : q.natDegree ≤ d2) :
    (p * q).coeff (d1 + d2) = p.coeff d1 * q.coeff d2 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * q.coeff j)]
  rw [Finset.sum_eq_single d1]
  · simp
  · intro k hk hne
    have hlt : k < d1 ∨ d1 < k := lt_or_gt_of_ne hne
    rcases hlt with h1 | h2
    · have hgt : q.natDegree < d1 + d2 - k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
    · have hgt : p.natDegree < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_range.mpr (by omega))

private lemma eval_of_natDegree_le_two {R : Type*} [CommRing R]
    (g : R[X]) (hg : g.natDegree ≤ 2) (u : R) :
    g.eval u = g.coeff 0 + g.coeff 1 * u + g.coeff 2 * u ^ 2 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hg)]
  simp [Finset.sum_range_succ]

private lemma eval_of_natDegree_le_four {R : Type*} [CommRing R]
    (f : R[X]) (hf : f.natDegree ≤ 4) (v : R) :
    f.eval v = f.coeff 0 + f.coeff 1 * v + f.coeff 2 * v ^ 2 +
      f.coeff 3 * v ^ 3 + f.coeff 4 * v ^ 4 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf)]
  simp [Finset.sum_range_succ]

/-- Explicit closed-form expansion of Mathlib's `(2, 2)` Sylvester resultant. -/
lemma resultant_2_2_eq {R : Type*} [CommRing R] (f g : R[X]) :
    Polynomial.resultant f g 2 2 =
      g.coeff 0 * (g.coeff 0 * f.coeff 2 ^ 2 - f.coeff 1 * g.coeff 1 * f.coeff 2 +
        f.coeff 0 * g.coeff 2 * f.coeff 2 + f.coeff 1 ^ 2 * g.coeff 2 -
        2 * f.coeff 0 * g.coeff 2 * f.coeff 2) +
      f.coeff 0 * (g.coeff 1 ^ 2 * f.coeff 2 - g.coeff 0 * g.coeff 2 * f.coeff 2 -
        g.coeff 1 * f.coeff 1 * g.coeff 2 + f.coeff 0 * g.coeff 2 ^ 2) := by
  unfold Polynomial.resultant
  let M : Matrix (Fin 4) (Fin 4) R := Polynomial.sylvester f g 2 2
  have hM : ∀ i j : Fin 4, M i j =
      if (j : ℕ) < 2 then
        if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ (j : ℕ) + 2 then g.coeff ((i : ℕ) - (j : ℕ)) else 0
      else
        if (j : ℕ) - 2 ≤ (i : ℕ) ∧ (i : ℕ) ≤ (j : ℕ) then f.coeff ((i : ℕ) - ((j : ℕ) - 2)) else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [M, Polynomial.sylvester, Fin.addCases]
  change M.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.castSucc, Fin.succ,
    hM]
  norm_num
  ring

/-- Fixed-degree `(2, 2)` resultant when `f = C α` (degree drop to `0`). -/
lemma resultant_2_2_C {R : Type*} [CommRing R] (α : R) (g : R[X]) :
    Polynomial.resultant (C α) g 2 2 = α ^ 2 * (g.coeff 2) ^ 2 := by
  rw [resultant_2_2_eq]
  simp [Polynomial.coeff_C]
  ring

/-- Fixed-degree `(2, 2)` resultant when `f = C α * (X - C u1)` (degree drop to `1`). -/
lemma resultant_2_2_linear {R : Type*} [CommRing R] (α u1 : R) (g : R[X])
    (hg : g.natDegree ≤ 2) :
    Polynomial.resultant (C α * (X - C u1)) g 2 2 = α ^ 2 * g.coeff 2 * g.eval u1 := by
  rw [resultant_2_2_eq, eval_of_natDegree_le_two g hg u1]
  have h0 : (C α * (X - C u1)).coeff 0 = -(α * u1) := by simp
  have h1 : (C α * (X - C u1)).coeff 1 = α := by simp
  have h2 : (C α * (X - C u1)).coeff 2 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_X_sub_C_le α u1).trans_lt (by omega))
  rw [h0, h1, h2]
  ring

/-- Fixed-degree `(2, 2)` resultant when `f = C α * ((X - C u1) * (X - C u2))`. -/
lemma resultant_2_2_quad {R : Type*} [CommRing R] (α u1 u2 : R) (g : R[X])
    (hg : g.natDegree ≤ 2) :
    Polynomial.resultant (C α * ((X - C u1) * (X - C u2))) g 2 2 =
      α ^ 2 * g.eval u1 * g.eval u2 := by
  rw [resultant_2_2_eq, eval_of_natDegree_le_two g hg u1, eval_of_natDegree_le_two g hg u2]
  have hpoly : C α * ((X - C u1) * (X - C u2)) =
      C α * X ^ 2 - C (α * (u1 + u2)) * X + C (α * u1 * u2) := by
    simp only [map_add, map_mul]
    ring
  rw [hpoly]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  ring

private lemma sylv42_entry {R : Type*} [CommRing R] (f g : R[X]) (i j : Fin 6) :
    Polynomial.sylvester f g 4 2 i j =
      if (j : ℕ) < 4 then
        if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ (j : ℕ) + 2 then g.coeff ((i : ℕ) - (j : ℕ)) else 0
      else
        if (j : ℕ) - 4 ≤ (i : ℕ) ∧ (i : ℕ) ≤ (j : ℕ) then f.coeff ((i : ℕ) - ((j : ℕ) - 4)) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Polynomial.sylvester, Fin.addCases]

/-- Fixed-degree `(4, 2)` resultant when `g = C δ` (2-torsion repeated-last-pair case):
`sylvester f (C δ) 4 2` is already upper triangular. -/
lemma resultant_4_2_C {R : Type*} [CommRing R] (f : R[X]) (δ : R) :
    Polynomial.resultant f (C δ) 4 2 = δ ^ 4 * (f.coeff 4) ^ 2 := by
  unfold Polynomial.resultant
  have htri : (Polynomial.sylvester f (C δ) 4 2).BlockTriangular id := by
    intro i j hij
    change (j : ℕ) < (i : ℕ) at hij
    fin_cases i <;> fin_cases j <;> simp_all [sylv42_entry, Polynomial.coeff_C]
  rw [Matrix.det_of_upperTriangular htri, Fin.prod_univ_six]
  simp [sylv42_entry, Polynomial.coeff_C]
  ring

private def permLin : Equiv.Perm (Fin 6) :=
  Equiv.swap (0 : Fin 6) 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4

private lemma sign_permLin : Equiv.Perm.sign permLin = 1 := by
  simp [permLin, Equiv.Perm.sign_swap]

private def ULin {R : Type*} [CommRing R] (v0 : R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j =>
    if i = 0 then
      if j = 0 then 1
      else if j = 1 then v0
      else if j = 2 then v0 ^ 2
      else if j = 3 then v0 ^ 3
      else if j = 4 then v0 ^ 4
      else 0
    else if i = j then 1 else 0

private lemma det_ULin {R : Type*} [CommRing R] (v0 : R) : (ULin v0).det = 1 := by
  have htri : (ULin v0).BlockTriangular id := by
    intro i j hij
    change (j : ℕ) < (i : ℕ) at hij
    fin_cases i <;> fin_cases j <;> simp_all [ULin]
  rw [Matrix.det_of_upperTriangular htri, Fin.prod_univ_six]
  simp [ULin]

/-- Fixed-degree `(4, 2)` resultant when `g = C δ * (X - C v0)` (non-2-torsion
repeated-last-pair case): upper-triangularized via `ULin v0` and the 5-cycle `permLin`. -/
lemma resultant_4_2_linear {R : Type*} [CommRing R] (f : R[X]) (hf : f.natDegree ≤ 4)
    (δ v0 : R) :
    Polynomial.resultant f (C δ * (X - C v0)) 4 2 = δ ^ 4 * f.coeff 4 * f.eval v0 := by
  unfold Polynomial.resultant
  let g : R[X] := C δ * (X - C v0)
  have hg0 : g.coeff 0 = -(δ * v0) := by simp [g]
  have hg1 : g.coeff 1 = δ := by simp [g]
  have hg2 : g.coeff 2 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_X_sub_C_le δ v0).trans_lt (by omega))
  let M : Matrix (Fin 6) (Fin 6) R := Polynomial.sylvester f g 4 2
  let B : Matrix (Fin 6) (Fin 6) R := ULin v0 * M
  let Q : Matrix (Fin 6) (Fin 6) R := B.submatrix permLin id
  have hQdet : Q.det = M.det := by
    change (B.submatrix permLin id).det = M.det
    rw [Matrix.det_permute, sign_permLin]
    simp [B, Matrix.det_mul, det_ULin]
  have hB_ge1 : ∀ i j : Fin 6, i ≠ 0 → B i j = M i j := by
    intro i j hi
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases i <;> first | exact absurd rfl hi | simp [ULin]
  have hB_0 : ∀ j : Fin 6, (j : ℕ) < 4 → B 0 j = 0 := by
    intro j hj
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases j <;> first | (dsimp at hj; omega) |
      (simp [ULin, M, sylv42_entry, hg0, hg1, hg2]; ring)
  have hB_04 : B 0 4 = f.eval v0 := by
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_six, eval_of_natDegree_le_four f hf v0]
    simp [ULin, M, sylv42_entry]
    ring
  have hp0 : permLin 0 = 1 := by decide
  have hp1 : permLin 1 = 2 := by decide
  have hp2 : permLin 2 = 3 := by decide
  have hp3 : permLin 3 = 4 := by decide
  have hp4 : permLin 4 = 0 := by decide
  have hp5 : permLin 5 = 5 := by decide
  have htri : Q.BlockTriangular id := by
    intro i j hij
    change (j : ℕ) < (i : ℕ) at hij
    fin_cases i
    · dsimp at hij; omega
    · fin_cases j <;> first | (dsimp at hij; omega) |
        (change B (permLin 1) _ = 0; rw [hp1, hB_ge1 2 _ (by decide)]; simp [M, sylv42_entry, hg2])
    · fin_cases j <;> first | (dsimp at hij; omega) |
        (change B (permLin 2) _ = 0; rw [hp2, hB_ge1 3 _ (by decide)]; simp [M, sylv42_entry, hg2])
    · fin_cases j <;> first | (dsimp at hij; omega) |
        (change B (permLin 3) _ = 0; rw [hp3, hB_ge1 4 _ (by decide)]; simp [M, sylv42_entry, hg2])
    · change B (permLin 4) j = 0
      rw [hp4]
      exact hB_0 j hij
    · change B (permLin 5) j = 0
      rw [hp5, hB_ge1 5 j (by decide)]
      fin_cases j <;> first | (dsimp at hij; omega) | simp [M, sylv42_entry, hg2]
  rw [← hQdet, Matrix.det_of_upperTriangular htri, Fin.prod_univ_six]
  have hdiag0 : Q 0 0 = δ := by
    change B (permLin 0) 0 = δ
    rw [hp0, hB_ge1 1 0 (by decide)]; simp [M, sylv42_entry, hg1]
  have hdiag1 : Q 1 1 = δ := by
    change B (permLin 1) 1 = δ
    rw [hp1, hB_ge1 2 1 (by decide)]; simp [M, sylv42_entry, hg1]
  have hdiag2 : Q 2 2 = δ := by
    change B (permLin 2) 2 = δ
    rw [hp2, hB_ge1 3 2 (by decide)]; simp [M, sylv42_entry, hg1]
  have hdiag3 : Q 3 3 = δ := by
    change B (permLin 3) 3 = δ
    rw [hp3, hB_ge1 4 3 (by decide)]; simp [M, sylv42_entry, hg1]
  have hdiag4 : Q 4 4 = f.eval v0 := by
    change B (permLin 4) 4 = f.eval v0
    rw [hp4, hB_04]
  have hdiag5 : Q 5 5 = f.coeff 4 := by
    change B (permLin 5) 5 = f.coeff 4
    rw [hp5, hB_ge1 5 5 (by decide)]; simp [M, sylv42_entry]
  rw [hdiag0, hdiag1, hdiag2, hdiag3, hdiag4, hdiag5]
  ring

private def permQuadRow : Equiv.Perm (Fin 6) :=
  Equiv.swap (0 : Fin 6) 2 * Equiv.swap 2 4 * Equiv.swap 1 3 * Equiv.swap 3 5 * Equiv.swap 4 5

private def permQuadCol : Equiv.Perm (Fin 6) :=
  Equiv.swap (4 : Fin 6) 5

private lemma sign_permQuadRow : Equiv.Perm.sign permQuadRow = -1 := by
  simp [permQuadRow, Equiv.Perm.sign_swap]

private lemma sign_permQuadCol : Equiv.Perm.sign permQuadCol = -1 := by
  simp [permQuadCol, Equiv.Perm.sign_swap]

private def UQuad {R : Type*} [CommRing R] (v0 v1 : R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j =>
    if i = 0 then
      if j = 0 then 1
      else if j = 1 then v0
      else if j = 2 then v0 ^ 2
      else if j = 3 then v0 ^ 3
      else if j = 4 then v0 ^ 4
      else v0 ^ 5
    else if i = 1 then
      if j = 0 then 0
      else if j = 1 then 1
      else if j = 2 then v0 + v1
      else if j = 3 then v0 ^ 2 + v0 * v1 + v1 ^ 2
      else if j = 4 then v0 ^ 3 + v0 ^ 2 * v1 + v0 * v1 ^ 2 + v1 ^ 3
      else v0 ^ 4 + v0 ^ 3 * v1 + v0 ^ 2 * v1 ^ 2 + v0 * v1 ^ 3 + v1 ^ 4
    else if i = j then 1 else 0

private def VQuad {R : Type*} [CommRing R] (v0 : R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j =>
    if i = 4 ∧ j = 5 then -v0
    else if i = j then 1 else 0

private lemma det_UQuad {R : Type*} [CommRing R] (v0 v1 : R) : (UQuad v0 v1).det = 1 := by
  have htri : (UQuad v0 v1).BlockTriangular id := by
    intro i j hij
    change (j : ℕ) < (i : ℕ) at hij
    fin_cases i <;> fin_cases j <;> simp_all [UQuad]
  rw [Matrix.det_of_upperTriangular htri, Fin.prod_univ_six]
  simp [UQuad]

private lemma det_VQuad {R : Type*} [CommRing R] (v0 : R) : (VQuad v0).det = 1 := by
  have htri : (VQuad v0).BlockTriangular id := by
    intro i j hij
    change (j : ℕ) < (i : ℕ) at hij
    fin_cases i <;> fin_cases j <;> simp_all [VQuad]
  rw [Matrix.det_of_upperTriangular htri, Fin.prod_univ_six]
  simp [VQuad]

/-- Fixed-degree `(4, 2)` resultant when `g = C δ * (X - C v0) * (X - C v1)`
(generic quadratic case, including `v0 = v1`): upper-triangularized via `UQuad`, `VQuad`,
and the odd row/column permutations `permQuadRow`, `permQuadCol`. -/
lemma resultant_4_2_quad {R : Type*} [CommRing R] (f : R[X]) (hf : f.natDegree ≤ 4)
    (δ v0 v1 : R) :
    Polynomial.resultant f (C δ * (X - C v0) * (X - C v1)) 4 2 =
      δ ^ 4 * f.eval v0 * f.eval v1 := by
  unfold Polynomial.resultant
  let g : R[X] := C δ * (X - C v0) * (X - C v1)
  have hg_eq : g = C δ * X ^ 2 - C (δ * (v0 + v1)) * X + C (δ * v0 * v1) := by
    dsimp only [g]
    simp only [map_add, map_mul]
    ring
  have hg0 : g.coeff 0 = δ * v0 * v1 := by
    rw [hg_eq]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  have hg1 : g.coeff 1 = -(δ * (v0 + v1)) := by
    rw [hg_eq]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  have hg2 : g.coeff 2 = δ := by
    rw [hg_eq]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  let M : Matrix (Fin 6) (Fin 6) R := Polynomial.sylvester f g 4 2
  let B : Matrix (Fin 6) (Fin 6) R := UQuad v0 v1 * M
  let P : Matrix (Fin 6) (Fin 6) R := B * VQuad v0
  let Q : Matrix (Fin 6) (Fin 6) R := P.submatrix permQuadRow permQuadCol
  have hQdet : Q.det = M.det := by
    have hsub : Q = (P.submatrix id permQuadCol).submatrix permQuadRow id := rfl
    have hcol : (P.submatrix id permQuadCol).det = Equiv.Perm.sign permQuadCol * P.det := by
      rw [← Matrix.det_transpose]
      have ht : (P.submatrix id permQuadCol)ᵀ = Pᵀ.submatrix permQuadCol id := rfl
      rw [ht, Matrix.det_permute, Matrix.det_transpose]
    rw [hsub, Matrix.det_permute, hcol, sign_permQuadRow, sign_permQuadCol]
    simp [P, B, Matrix.det_mul, det_UQuad, det_VQuad]
  have hP_col : ∀ i j : Fin 6, P i j = if j = 5 then B i 5 - v0 * B i 4 else B i j := by
    intro i j
    dsimp only [P]
    rw [Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases j <;> simp [VQuad] <;> ring
  have hB_ge2 : ∀ i j : Fin 6, 2 ≤ (i : ℕ) → B i j = M i j := by
    intro i j hi
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases i <;> first | (dsimp at hi; omega) | simp [UQuad]
  have hB_0 : ∀ j : Fin 6, (j : ℕ) < 4 → B 0 j = 0 := by
    intro j hj
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases j <;> first | (dsimp at hj; omega) | (simp [UQuad, M, sylv42_entry, hg0, hg1, hg2]; ring)
  have hB_1 : ∀ j : Fin 6, (j : ℕ) < 4 → B 1 j = 0 := by
    intro j hj
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases j <;> first | (dsimp at hj; omega) | (simp [UQuad, M, sylv42_entry, hg0, hg1, hg2]; ring)
  have hB_04 : B 0 4 = f.eval v0 := by
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_six, eval_of_natDegree_le_four f hf v0]
    simp [UQuad, M, sylv42_entry]; ring
  have hB_05 : B 0 5 = v0 * f.eval v0 := by
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_six, eval_of_natDegree_le_four f hf v0]
    simp [UQuad, M, sylv42_entry]; ring
  have hP_05 : P 0 5 = 0 := by
    rw [hP_col]; simp [hB_04, hB_05]
  have hP_15 : P 1 5 = f.eval v1 := by
    rw [hP_col]; simp only [↓reduceIte]
    dsimp only [B]
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_six,
      eval_of_natDegree_le_four f hf v1]
    simp [UQuad, M, sylv42_entry]; ring
  have hr0 : permQuadRow 0 = 2 := by decide
  have hr1 : permQuadRow 1 = 3 := by decide
  have hr2 : permQuadRow 2 = 4 := by decide
  have hr3 : permQuadRow 3 = 5 := by decide
  have hr4 : permQuadRow 4 = 1 := by decide
  have hr5 : permQuadRow 5 = 0 := by decide
  have hc0 : permQuadCol 0 = 0 := by decide
  have hc1 : permQuadCol 1 = 1 := by decide
  have hc2 : permQuadCol 2 = 2 := by decide
  have hc3 : permQuadCol 3 = 3 := by decide
  have hc4 : permQuadCol 4 = 5 := by decide
  have hc5 : permQuadCol 5 = 4 := by decide
  have hpc : ∀ j : Fin 6, (j : ℕ) < 4 → permQuadCol j = j := by decide
  have htri : Q.BlockTriangular id := by
    intro i j hij
    change (j : ℕ) < (i : ℕ) at hij
    fin_cases i
    · dsimp at hij; omega
    · change P (permQuadRow 1) (permQuadCol j) = 0
      rw [hr1, hpc j (by dsimp at hij; omega), hP_col,
        if_neg (by intro h; subst h; dsimp at hij; omega), hB_ge2 3 j (by decide)]
      have hj0 : j = 0 := Fin.ext (by dsimp at hij; omega)
      subst hj0; simp [M, sylv42_entry]
    · change P (permQuadRow 2) (permQuadCol j) = 0
      rw [hr2, hpc j (by dsimp at hij; omega), hP_col,
        if_neg (by intro h; subst h; dsimp at hij; omega), hB_ge2 4 j (by decide)]
      fin_cases j <;> first | (dsimp at hij; omega) | simp [M, sylv42_entry]
    · change P (permQuadRow 3) (permQuadCol j) = 0
      rw [hr3, hpc j (by dsimp at hij; omega), hP_col,
        if_neg (by intro h; subst h; dsimp at hij; omega), hB_ge2 5 j (by decide)]
      fin_cases j <;> first | (dsimp at hij; omega) | simp [M, sylv42_entry]
    · change P (permQuadRow 4) (permQuadCol j) = 0
      rw [hr4, hpc j hij, hP_col, if_neg (by intro h; subst h; dsimp at hij; omega)]
      exact hB_1 j hij
    · change P (permQuadRow 5) (permQuadCol j) = 0
      by_cases hj4 : (j : ℕ) < 4
      · rw [hr5, hpc j hj4, hP_col, if_neg (by intro h; subst h; omega)]
        exact hB_0 j hj4
      · have hj : j = 4 := Fin.ext (by dsimp at hij; omega)
        subst hj
        rw [hr5, hc4]
        exact hP_05
  rw [← hQdet, Matrix.det_of_upperTriangular htri, Fin.prod_univ_six]
  have hd0 : Q 0 0 = δ := by
    change P (permQuadRow 0) (permQuadCol 0) = δ
    rw [hr0, hc0, hP_col, if_neg (by decide), hB_ge2 2 0 (by decide)]; simp [M, sylv42_entry, hg2]
  have hd1 : Q 1 1 = δ := by
    change P (permQuadRow 1) (permQuadCol 1) = δ
    rw [hr1, hc1, hP_col, if_neg (by decide), hB_ge2 3 1 (by decide)]; simp [M, sylv42_entry, hg2]
  have hd2 : Q 2 2 = δ := by
    change P (permQuadRow 2) (permQuadCol 2) = δ
    rw [hr2, hc2, hP_col, if_neg (by decide), hB_ge2 4 2 (by decide)]; simp [M, sylv42_entry, hg2]
  have hd3 : Q 3 3 = δ := by
    change P (permQuadRow 3) (permQuadCol 3) = δ
    rw [hr3, hc3, hP_col, if_neg (by decide), hB_ge2 5 3 (by decide)]; simp [M, sylv42_entry, hg2]
  have hd4 : Q 4 4 = f.eval v1 := by
    change P (permQuadRow 4) (permQuadCol 4) = f.eval v1
    rw [hr4, hc4, hP_15]
  have hd5 : Q 5 5 = f.eval v0 := by
    change P (permQuadRow 5) (permQuadCol 5) = f.eval v0
    rw [hr5, hc5, hP_col, if_neg (by decide)]; exact hB_04
  rw [hd0, hd1, hd2, hd3, hd4, hd5]
  ring

/-! ## Section 4: Short Weierstrass curve arithmetic and unconditional S3 / S4 factorizations -/

lemma shortCurve_equation_iff {F : Type*} [Field F] (a b x y : F) :
    (shortCurve F a b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [Affine.equation_iff]
  simp only [shortCurve, WeierstrassCurve.toAffine]
  constructor <;> intro h <;> linear_combination h

lemma shortCurve_negY {F : Type*} [Field F] (a b x y : F) :
    (shortCurve F a b).toAffine.negY x y = -y := by
  simp [shortCurve, Affine.negY]

lemma shortCurve_nonsingular_two_torsion {F : Type*} [Field F] {a b x0 : F}
    (h0 : Affine.Nonsingular (shortCurve F a b) x0 0) :
    3 * x0 ^ 2 + a ≠ 0 := by
  rw [Affine.nonsingular_iff] at h0
  rcases h0.2 with hx | hy
  · intro hzero
    apply hx
    have ha : a = -(3 * x0 ^ 2) := by linear_combination hzero
    simp only [shortCurve, WeierstrassCurve.toAffine, ha]
    ring
  · exfalso
    apply hy
    simp [shortCurve, WeierstrassCurve.toAffine]

lemma affine_point_eq_or_neg_of_x_eq {F : Type*} [Field F] [DecidableEq F]
    {a b x1 y1 x2 y2 : F}
    {h1 : Affine.Nonsingular (shortCurve F a b) x1 y1}
    {h2 : Affine.Nonsingular (shortCurve F a b) x2 y2}
    (hx : x1 = x2) :
    Affine.Point.some x1 y1 h1 = Affine.Point.some x2 y2 h2 ∨
      Affine.Point.some x1 y1 h1 = -Affine.Point.some x2 y2 h2 := by
  subst hx
  have heq1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b := (shortCurve_equation_iff a b x1 y1).mp h1.1
  have heq2 : y2 ^ 2 = x1 ^ 3 + a * x1 + b := (shortCurve_equation_iff a b x1 y2).mp h2.1
  have hdiff : (y1 - y2) * (y1 + y2) = 0 := by linear_combination heq1 - heq2
  rcases mul_eq_zero.mp hdiff with hminus | hplus
  · left
    have hy : y1 = y2 := sub_eq_zero.mp hminus
    subst hy; rfl
  · right
    have hy : y1 = -y2 := by linear_combination hplus
    rw [Affine.Point.neg_some, Affine.Point.some.injEq]
    exact ⟨rfl, by simp [shortCurve, hy]⟩

private lemma S3poly_factor_distinct_x {F : Type*} [Field F] [DecidableEq F]
    {a b x0 y0 x1 y1 : F}
    (h0 : Affine.Nonsingular (shortCurve F a b) x0 y0)
    (h1 : Affine.Nonsingular (shortCurve F a b) x1 y1)
    (hx : x0 ≠ x1) :
    let W := shortCurve F a b
    let P0 : Affine.Point W := Affine.Point.some x0 y0 h0
    let P1 : Affine.Point W := Affine.Point.some x1 y1 h1
    S3poly a b x0 x1 = C ((x0 - x1) ^ 2) * ptFactor (P0 + P1) * ptFactor (P0 - P1) := by
  intro W P0 P1
  have heq0 : y0 ^ 2 = x0 ^ 3 + a * x0 + b := (shortCurve_equation_iff a b x0 y0).mp h0.1
  have heq1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b := (shortCurve_equation_iff a b x1 y1).mp h1.1
  have hneg1_ns : Affine.Nonsingular W x1 (-y1) := by
    have hneg := (Affine.nonsingular_neg (W' := W) (x := x1) (y := y1)).mpr h1
    simpa [W, shortCurve] using hneg
  have hnegP1 : -P1 = Affine.Point.some x1 (-y1) hneg1_ns := by
    dsimp only [P1]
    rw [Affine.Point.neg_some, Affine.Point.some.injEq]
    exact ⟨rfl, by simp [W, shortCurve]⟩
  have hnot_opp1 : ¬ (x0 = x1 ∧ y0 = Affine.negY W x1 y1) := fun h => hx h.1
  have hnot_opp2 : ¬ (x0 = x1 ∧ y0 = Affine.negY W x1 (-y1)) := fun h => hx h.1
  have hadd : P0 + P1 = Affine.Point.some
      (Affine.addX W x0 x1 (Affine.slope W x0 x1 y0 y1))
      (Affine.addY W x0 x1 y0 (Affine.slope W x0 x1 y0 y1))
      (Affine.nonsingular_add h0 h1 hnot_opp1) :=
    Affine.Point.add_some hnot_opp1
  have hsub : P0 - P1 = Affine.Point.some
      (Affine.addX W x0 x1 (Affine.slope W x0 x1 y0 (-y1)))
      (Affine.addY W x0 x1 y0 (Affine.slope W x0 x1 y0 (-y1)))
      (Affine.nonsingular_add h0 hneg1_ns hnot_opp2) := by
    rw [sub_eq_add_neg, hnegP1]
    exact Affine.Point.add_some hnot_opp2
  rw [hadd, hsub, ptFactor_some, ptFactor_some]
  set xp := Affine.addX W x0 x1 (Affine.slope W x0 x1 y0 y1)
  set xm := Affine.addX W x0 x1 (Affine.slope W x0 x1 y0 (-y1))
  have hdx : x0 - x1 ≠ 0 := sub_ne_zero.mpr hx
  have hxp : xp = ((y0 - y1) / (x0 - x1)) ^ 2 - x0 - x1 := by
    simp [xp, W, shortCurve, Affine.addX, Affine.slope, hx]
  have hxm : xm = ((y0 + y1) / (x0 - x1)) ^ 2 - x0 - x1 := by
    have : y0 - -y1 = y0 + y1 := sub_neg_eq_add y0 y1
    simp [xm, W, shortCurve, Affine.addX, Affine.slope, hx, this]
  have h0' : y0 ^ 4 = (x0 ^ 3 + a * x0 + b) ^ 2 := by
    calc y0 ^ 4 = (y0 ^ 2) ^ 2 := by ring
      _ = (x0 ^ 3 + a * x0 + b) ^ 2 := by rw [heq0]
  have h1' : y1 ^ 4 = (x1 ^ 3 + a * x1 + b) ^ 2 := by
    calc y1 ^ 4 = (y1 ^ 2) ^ 2 := by ring
      _ = (x1 ^ 3 + a * x1 + b) ^ 2 := by rw [heq1]
  have hsum : (x0 - x1) ^ 2 * (xp + xm) = 2 * ((x0 + x1) * (x0 * x1 + a) + 2 * b) := by
    rw [hxp, hxm]
    field_simp [hdx]
    ring_nf
    rw [heq0, heq1]
    ring
  have hprod : (x0 - x1) ^ 2 * (xp * xm) = (x0 * x1 - a) ^ 2 - 4 * b * (x0 + x1) := by
    rw [hxp, hxm]
    field_simp [hdx]
    ring_nf
    rw [h0', h1', heq0, heq1]
    ring
  have hrhs : C ((x0 - x1) ^ 2) * (X - C xp) * (X - C xm) =
      C ((x0 - x1) ^ 2) * X ^ 2 - C ((x0 - x1) ^ 2 * (xp + xm)) * X +
      C ((x0 - x1) ^ 2 * (xp * xm)) := by
    simp only [map_add, map_mul]
    ring
  rw [hrhs, hsum, hprod]
  rfl

private lemma S3poly_factor_double_nonzero_y {F : Type*} [Field F] [DecidableEq F]
    {a b x0 y0 : F} (h2 : (2 : F) ≠ 0)
    (h0 : Affine.Nonsingular (shortCurve F a b) x0 y0)
    (hy0 : y0 ≠ 0) :
    let W := shortCurve F a b
    let P0 : Affine.Point W := Affine.Point.some x0 y0 h0
    S3poly a b x0 x0 = C (-(4 * y0 ^ 2)) * ptFactor (P0 + P0) := by
  intro W P0
  have heq0 : y0 ^ 2 = x0 ^ 3 + a * x0 + b := (shortCurve_equation_iff a b x0 y0).mp h0.1
  have h2y : 2 * y0 ≠ 0 := mul_ne_zero h2 hy0
  have hnot_opp : ¬ (x0 = x0 ∧ y0 = Affine.negY W x0 y0) := by
    intro h
    rw [shortCurve_negY] at h
    apply h2y
    linear_combination h.2
  have hadd : P0 + P0 = Affine.Point.some
      (Affine.addX W x0 x0 (Affine.slope W x0 x0 y0 y0))
      (Affine.addY W x0 x0 y0 (Affine.slope W x0 x0 y0 y0))
      (Affine.nonsingular_add h0 h0 hnot_opp) :=
    Affine.Point.add_some hnot_opp
  rw [hadd, ptFactor_some]
  set xd := Affine.addX W x0 x0 (Affine.slope W x0 x0 y0 y0)
  have hxd : xd = ((3 * x0 ^ 2 + a) / (2 * y0)) ^ 2 - 2 * x0 := by
    have hneq : y0 ≠ -y0 := by
      intro h; apply h2y; linear_combination h
    simp [xd, W, shortCurve, Affine.addX, Affine.slope, hneq]
    ring
  have hc2 : (x0 - x0) ^ 2 = 0 := by ring
  have hc1 : 2 * ((x0 + x0) * (x0 * x0 + a) + 2 * b) = 4 * y0 ^ 2 := by
    linear_combination -4 * heq0
  have hc0 : (x0 * x0 - a) ^ 2 - 4 * b * (x0 + x0) = (4 * y0 ^ 2) * xd := by
    rw [hxd]
    field_simp [h2, hy0]
    ring_nf
    rw [heq0]
    ring
  unfold S3poly
  rw [hc2, hc1, hc0, map_zero, zero_mul, zero_sub]
  simp only [map_neg, map_mul]
  ring

/-- **Unconditional `S3poly` projective factorization**: for ANY two nonsingular affine points
`P0 = (x0, y0)` and `P1 = (x1, y1)` on `shortCurve F a b` (characteristic `≠ 2`), there exists
a nonzero scalar `α : F` such that `S3poly a b x0 x1 = C α * ptFactor (P0 + P1) * ptFactor (P0 - P1)`.
Covers distinct x-coordinates, non-2-torsion doubling (`P1 = ±P0, y0 ≠ 0`), and 2-torsion (`y0 = 0`). -/
theorem S3poly_factor_unconditional {F : Type*} [Field F] [DecidableEq F]
    {a b x0 y0 x1 y1 : F} (h2 : (2 : F) ≠ 0)
    (h0 : Affine.Nonsingular (shortCurve F a b) x0 y0)
    (h1 : Affine.Nonsingular (shortCurve F a b) x1 y1) :
    let P0 : Affine.Point (shortCurve F a b) := Affine.Point.some x0 y0 h0
    let P1 : Affine.Point (shortCurve F a b) := Affine.Point.some x1 y1 h1
    ∃ α : F, α ≠ 0 ∧ S3poly a b x0 x1 = C α * ptFactor (P0 + P1) * ptFactor (P0 - P1) := by
  intro P0 P1
  by_cases hx : x0 = x1
  · subst hx
    rcases affine_point_eq_or_neg_of_x_eq (h1 := h1) (h2 := h0) rfl with hP1 | hP1
    · have hP1' : P1 = P0 := hP1
      by_cases hy0 : y0 = 0
      · have heq0 : 0 = x0 ^ 3 + a * x0 + b := by
          have := (shortCurve_equation_iff a b x0 y0).mp h0.1
          simpa [hy0] using this
        have h3ne : 3 * x0 ^ 2 + a ≠ 0 := by
          subst hy0
          exact shortCurve_nonsingular_two_torsion h0
        have hnegP0 : -P0 = P0 := by
          dsimp only [P0]
          rw [Affine.Point.neg_some, Affine.Point.some.injEq]
          exact ⟨rfl, by simp [shortCurve, hy0]⟩
        have hsum0 : P0 + P1 = 0 := by
          calc P0 + P1 = -P0 + P0 := by rw [hP1', hnegP0]
            _ = 0 := neg_add_cancel P0
        have hsub0 : P0 - P1 = 0 := by rw [hP1', sub_self]
        refine ⟨(3 * x0 ^ 2 + a) ^ 2, pow_ne_zero 2 h3ne, ?_⟩
        rw [hsum0, hsub0, ptFactor_zero, mul_one, mul_one]
        unfold S3poly
        have h1' : (x0 - x0) ^ 2 = 0 := by ring
        have h2' : 2 * ((x0 + x0) * (x0 * x0 + a) + 2 * b) = 0 := by
          linear_combination -4 * heq0
        have h3' : (x0 * x0 - a) ^ 2 - 4 * b * (x0 + x0) = (3 * x0 ^ 2 + a) ^ 2 := by
          linear_combination 8 * x0 * heq0
        rw [h1', h2', h3']
        simp
      · have h4ne : -(4 * y0 ^ 2) ≠ 0 := by
          have : (2 * y0) ^ 2 = 4 * y0 ^ 2 := by ring
          rw [neg_ne_zero, ← this]
          exact pow_ne_zero 2 (mul_ne_zero h2 hy0)
        refine ⟨-(4 * y0 ^ 2), h4ne, ?_⟩
        rw [hP1', sub_self, ptFactor_zero, mul_one]
        exact S3poly_factor_double_nonzero_y h2 h0 hy0
    · have hP1' : P1 = -P0 := hP1
      by_cases hy0 : y0 = 0
      · have heq0 : 0 = x0 ^ 3 + a * x0 + b := by
          have := (shortCurve_equation_iff a b x0 y0).mp h0.1
          simpa [hy0] using this
        have h3ne : 3 * x0 ^ 2 + a ≠ 0 := by
          subst hy0
          exact shortCurve_nonsingular_two_torsion h0
        have hnegP0 : -P0 = P0 := by
          dsimp only [P0]
          rw [Affine.Point.neg_some, Affine.Point.some.injEq]
          exact ⟨rfl, by simp [shortCurve, hy0]⟩
        have hsum0 : P0 + P1 = 0 := by rw [hP1', add_neg_cancel]
        have hsub0 : P0 - P1 = 0 := by rw [hP1', hnegP0, sub_self]
        refine ⟨(3 * x0 ^ 2 + a) ^ 2, pow_ne_zero 2 h3ne, ?_⟩
        rw [hsum0, hsub0, ptFactor_zero, mul_one, mul_one]
        unfold S3poly
        have h1' : (x0 - x0) ^ 2 = 0 := by ring
        have h2' : 2 * ((x0 + x0) * (x0 * x0 + a) + 2 * b) = 0 := by
          linear_combination -4 * heq0
        have h3' : (x0 * x0 - a) ^ 2 - 4 * b * (x0 + x0) = (3 * x0 ^ 2 + a) ^ 2 := by
          linear_combination 8 * x0 * heq0
        rw [h1', h2', h3']
        simp
      · have h4ne : -(4 * y0 ^ 2) ≠ 0 := by
          have : (2 * y0) ^ 2 = 4 * y0 ^ 2 := by ring
          rw [neg_ne_zero, ← this]
          exact pow_ne_zero 2 (mul_ne_zero h2 hy0)
        refine ⟨-(4 * y0 ^ 2), h4ne, ?_⟩
        rw [hP1', add_neg_cancel, ptFactor_zero, mul_one, sub_neg_eq_add]
        exact S3poly_factor_double_nonzero_y h2 h0 hy0
  · refine ⟨(x0 - x1) ^ 2, pow_ne_zero 2 (sub_ne_zero.mpr hx), ?_⟩
    exact S3poly_factor_distinct_x h0 h1 hx

/-- **Unconditional `S4poly` projective factorization**: for ANY three nonsingular affine points
`P0, P1, P2` on `shortCurve F a b` (characteristic `≠ 2`), there exists a nonzero scalar `γ : F`
such that `S4poly a b x0 x1 x2` factors as
`C γ * ptFactor (P0+P1+P2) * ptFactor (P0+P1-P2) * ptFactor (P0-P1+P2) * ptFactor (P0-P1-P2)`. -/
theorem S4poly_factor_unconditional {F : Type*} [Field F] [DecidableEq F]
    {a b x0 y0 x1 y1 x2 y2 : F} (h2 : (2 : F) ≠ 0)
    (h0 : Affine.Nonsingular (shortCurve F a b) x0 y0)
    (h1 : Affine.Nonsingular (shortCurve F a b) x1 y1)
    (h2p : Affine.Nonsingular (shortCurve F a b) x2 y2) :
    let P0 : Affine.Point (shortCurve F a b) := Affine.Point.some x0 y0 h0
    let P1 : Affine.Point (shortCurve F a b) := Affine.Point.some x1 y1 h1
    let P2 : Affine.Point (shortCurve F a b) := Affine.Point.some x2 y2 h2p
    ∃ γ : F, γ ≠ 0 ∧
      S4poly a b x0 x1 x2 =
        C γ * ptFactor (P0 + P1 + P2) * ptFactor (P0 + P1 - P2) *
          ptFactor (P0 - P1 + P2) * ptFactor (P0 - P1 - P2) := by
  intro P0 P1 P2
  set Q1 := P0 + P1
  set Q2 := P0 - P1
  obtain ⟨α, hα, hS3⟩ := S3poly_factor_unconditional h2 h0 h1
  change S3poly a b x0 x1 = C α * ptFactor Q1 * ptFactor Q2 at hS3
  let g : (F[X])[X] := S3poly (C a) (C b) (C x2) X
  have hg_deg : g.natDegree ≤ 2 := S3poly_natDegree_le (C a) (C b) (C x2) X
  have hg_c2 : g.coeff 2 = (X - C x2) ^ 2 := by
    rw [S3poly_coeff_two]
    ring
  have hS4_def : S4poly a b x0 x1 x2 = Polynomial.resultant ((S3poly a b x0 x1).map C) g 2 2 := rfl
  rw [hS4_def, hS3]
  change ∃ γ : F, γ ≠ 0 ∧
    Polynomial.resultant ((C α * ptFactor Q1 * ptFactor Q2).map C) g 2 2 =
      C γ * ptFactor (Q1 + P2) * ptFactor (Q1 - P2) *
        ptFactor (Q2 + P2) * ptFactor (Q2 - P2)
  cases hQ1 : Q1 with
  | zero =>
    cases hQ2 : Q2 with
    | zero =>
      change ∃ γ : F, γ ≠ 0 ∧
        Polynomial.resultant ((C α * ptFactor (0 : Affine.Point (shortCurve F a b)) *
          ptFactor (0 : Affine.Point (shortCurve F a b))).map C) g 2 2 =
        C γ * ptFactor (0 + P2) * ptFactor (0 - P2) * ptFactor (0 + P2) * ptFactor (0 - P2)
      rw [ptFactor_zero, mul_one, mul_one, Polynomial.map_C, resultant_2_2_C, hg_c2]
      refine ⟨α ^ 2, pow_ne_zero 2 hα, ?_⟩
      simp only [zero_add, zero_sub, ptFactor_neg, P2, ptFactor_some, map_pow]
      ring
    | some u2 v2 hu2 =>
      change ∃ γ : F, γ ≠ 0 ∧
        Polynomial.resultant ((C α * ptFactor (0 : Affine.Point (shortCurve F a b)) *
          ptFactor (Affine.Point.some u2 v2 hu2)).map C) g 2 2 =
        C γ * ptFactor (0 + P2) * ptFactor (0 - P2) *
          ptFactor (Affine.Point.some u2 v2 hu2 + P2) *
          ptFactor (Affine.Point.some u2 v2 hu2 - P2)
      rw [ptFactor_zero, mul_one, ptFactor_some, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        resultant_2_2_linear (C α) (C u2) g hg_deg, hg_c2, S3poly_eval_C_swap]
      obtain ⟨β2, hβ2, hS3_2⟩ := S3poly_factor_unconditional h2 hu2 h2p
      rw [hS3_2]
      refine ⟨α ^ 2 * β2, mul_ne_zero (pow_ne_zero 2 hα) hβ2, ?_⟩
      simp only [zero_add, zero_sub, ptFactor_neg, map_mul, map_pow]
      have hP2f : ptFactor P2 = X - C x2 := ptFactor_some h2p
      rw [hP2f]
      ring
  | some u1 v1 hu1 =>
    cases hQ2 : Q2 with
    | zero =>
      change ∃ γ : F, γ ≠ 0 ∧
        Polynomial.resultant ((C α * ptFactor (Affine.Point.some u1 v1 hu1) *
          ptFactor (0 : Affine.Point (shortCurve F a b))).map C) g 2 2 =
        C γ * ptFactor (Affine.Point.some u1 v1 hu1 + P2) *
          ptFactor (Affine.Point.some u1 v1 hu1 - P2) *
          ptFactor (0 + P2) * ptFactor (0 - P2)
      rw [ptFactor_zero, mul_one, ptFactor_some, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        resultant_2_2_linear (C α) (C u1) g hg_deg, hg_c2, S3poly_eval_C_swap]
      obtain ⟨β1, hβ1, hS3_1⟩ := S3poly_factor_unconditional h2 hu1 h2p
      rw [hS3_1]
      refine ⟨α ^ 2 * β1, mul_ne_zero (pow_ne_zero 2 hα) hβ1, ?_⟩
      simp only [zero_add, zero_sub, ptFactor_neg, map_mul, map_pow]
      have hP2f : ptFactor P2 = X - C x2 := ptFactor_some h2p
      rw [hP2f]
      ring
    | some u2 v2 hu2 =>
      change ∃ γ : F, γ ≠ 0 ∧
        Polynomial.resultant ((C α * ptFactor (Affine.Point.some u1 v1 hu1) *
          ptFactor (Affine.Point.some u2 v2 hu2)).map C) g 2 2 =
        C γ * ptFactor (Affine.Point.some u1 v1 hu1 + P2) *
          ptFactor (Affine.Point.some u1 v1 hu1 - P2) *
          ptFactor (Affine.Point.some u2 v2 hu2 + P2) *
          ptFactor (Affine.Point.some u2 v2 hu2 - P2)
      rw [ptFactor_some, ptFactor_some, mul_assoc, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        resultant_2_2_quad (C α) (C u1) (C u2) g hg_deg, S3poly_eval_C_swap, S3poly_eval_C_swap]
      obtain ⟨β1, hβ1, hS3_1⟩ := S3poly_factor_unconditional h2 hu1 h2p
      obtain ⟨β2, hβ2, hS3_2⟩ := S3poly_factor_unconditional h2 hu2 h2p
      rw [hS3_1, hS3_2]
      refine ⟨α ^ 2 * β1 * β2, mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) hβ1) hβ2, ?_⟩
      simp only [map_mul, map_pow]
      ring

/-! ## Section 5: Unconditional signed-sum `iff` criterion for `S5evalFixed` -/

private lemma ptFactor4_natDegree_le {F : Type*} [Field F] {a b : F}
    (γ : F) (A0 A1 A2 A3 : Affine.Point (shortCurve F a b)) :
    (C γ * ptFactor A0 * ptFactor A1 * ptFactor A2 * ptFactor A3).natDegree ≤ 4 := by
  have d0 : (C γ * ptFactor A0).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (ptFactor_natDegree_le A0)
  have d1 : (C γ * ptFactor A0 * ptFactor A1).natDegree ≤ 2 :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add d0 (ptFactor_natDegree_le A1))
  have d2 : (C γ * ptFactor A0 * ptFactor A1 * ptFactor A2).natDegree ≤ 3 :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add d1 (ptFactor_natDegree_le A2))
  exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add d2 (ptFactor_natDegree_le A3))

private lemma ptFactor4_coeff_four_eq_zero_iff {F : Type*} [Field F] {a b : F}
    {γ : F} (hγ : γ ≠ 0) (A0 A1 A2 A3 : Affine.Point (shortCurve F a b)) :
    (C γ * ptFactor A0 * ptFactor A1 * ptFactor A2 * ptFactor A3).coeff 4 = 0 ↔
      A0 = 0 ∨ A1 = 0 ∨ A2 = 0 ∨ A3 = 0 := by
  have d0 : (C γ * ptFactor A0).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (ptFactor_natDegree_le A0)
  have d1 : (C γ * ptFactor A0 * ptFactor A1).natDegree ≤ 2 :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add d0 (ptFactor_natDegree_le A1))
  have d2 : (C γ * ptFactor A0 * ptFactor A1 * ptFactor A2).natDegree ≤ 3 :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add d1 (ptFactor_natDegree_le A2))
  have hc4 : (C γ * ptFactor A0 * ptFactor A1 * ptFactor A2 * ptFactor A3).coeff 4 =
      γ * (ptFactor A0).coeff 1 * (ptFactor A1).coeff 1 *
        (ptFactor A2).coeff 1 * (ptFactor A3).coeff 1 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, coeff_mul_add_of_natDegree_le d2 (ptFactor_natDegree_le A3)]
    rw [show (3 : ℕ) = 2 + 1 from rfl, coeff_mul_add_of_natDegree_le d1 (ptFactor_natDegree_le A2)]
    rw [show (2 : ℕ) = 1 + 1 from rfl, coeff_mul_add_of_natDegree_le d0 (ptFactor_natDegree_le A1)]
    simp [Polynomial.coeff_C_mul]
  rw [hc4]
  simp only [mul_eq_zero, hγ, false_or, ptFactor_coeff_one_eq_zero_iff, or_assoc]

private lemma ptFactor_eval_eq_zero_iff {F : Type*} [Field F] [DecidableEq F]
    {a b v w : F} (hv : Affine.Nonsingular (shortCurve F a b) v w)
    (A : Affine.Point (shortCurve F a b)) :
    (ptFactor A).eval v = 0 ↔
      A = Affine.Point.some v w hv ∨ A = -Affine.Point.some v w hv := by
  cases A with
  | zero =>
    simp only [ptFactor, Polynomial.eval_one, one_ne_zero, false_iff, not_or]
    constructor
    · intro h; cases h
    · intro h
      rw [Affine.Point.neg_some] at h
      cases h
  | some u y hu =>
    simp only [ptFactor, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero]
    constructor
    · intro huv
      exact affine_point_eq_or_neg_of_x_eq huv.symm
    · rintro (h | h)
      · exact (Affine.Point.some.inj h).1.symm
      · rw [Affine.Point.neg_some] at h
        exact (Affine.Point.some.inj h).1.symm

private lemma ptFactor4_eval_eq_zero_iff {F : Type*} [Field F] [DecidableEq F]
    {a b v w : F} (hv : Affine.Nonsingular (shortCurve F a b) v w)
    {γ : F} (hγ : γ ≠ 0) (A0 A1 A2 A3 : Affine.Point (shortCurve F a b)) :
    (C γ * ptFactor A0 * ptFactor A1 * ptFactor A2 * ptFactor A3).eval v = 0 ↔
      (A0 = Affine.Point.some v w hv ∨ A0 = -Affine.Point.some v w hv) ∨
      (A1 = Affine.Point.some v w hv ∨ A1 = -Affine.Point.some v w hv) ∨
      (A2 = Affine.Point.some v w hv ∨ A2 = -Affine.Point.some v w hv) ∨
      (A3 = Affine.Point.some v w hv ∨ A3 = -Affine.Point.some v w hv) := by
  simp only [Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero, hγ, false_or,
    ptFactor_eval_eq_zero_iff hv, or_assoc]

private lemma eq_or_neg_iff_add_signed_eq_zero {G : Type*} [AddCommGroup G]
    (A B : G) :
    (A = B ∨ A = -B) ↔ ∃ s : Bool, A + signedPt s B = 0 := by
  constructor
  · rintro (rfl | rfl)
    · exact ⟨false, by simp⟩
    · exact ⟨true, by simp⟩
  · rintro ⟨s, hs⟩
    cases s
    · left
      simp only [signedPt_false] at hs
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hs)
    · right
      simp only [signedPt_true] at hs
      exact eq_neg_of_add_eq_zero_left hs

private lemma match_B_iff_signed_pair {G : Type*} [AddCommGroup G]
    (A P3 P4 : G) :
    ((A = P3 + P4 ∨ A = -(P3 + P4)) ∨ (A = P3 - P4 ∨ A = -(P3 - P4))) ↔
      ∃ s3 s4 : Bool, A + signedPt s3 P3 + signedPt s4 P4 = 0 := by
  constructor
  · rintro (h | h)
    · obtain ⟨s, hs⟩ := (eq_or_neg_iff_add_signed_eq_zero A (P3 + P4)).mp h
      cases s
      · refine ⟨false, false, ?_⟩
        simp only [signedPt_false] at hs ⊢
        rw [← hs]; abel
      · refine ⟨true, true, ?_⟩
        simp only [signedPt_true] at hs ⊢
        rw [← hs]; abel
    · obtain ⟨s, hs⟩ := (eq_or_neg_iff_add_signed_eq_zero A (P3 - P4)).mp h
      cases s
      · refine ⟨false, true, ?_⟩
        simp only [signedPt_false, signedPt_true] at hs ⊢
        rw [← hs]; abel
      · refine ⟨true, false, ?_⟩
        simp only [signedPt_false, signedPt_true] at hs ⊢
        rw [← hs]; abel
  · rintro ⟨s3, s4, hs⟩
    cases s3 <;> cases s4
    · left; left
      simp only [signedPt_false] at hs
      exact eq_of_sub_eq_zero (by rw [← hs]; abel)
    · right; left
      simp only [signedPt_false, signedPt_true] at hs
      exact eq_of_sub_eq_zero (by rw [← hs]; abel)
    · right; right
      simp only [signedPt_false, signedPt_true] at hs
      exact eq_neg_of_add_eq_zero_left (by rw [← hs]; abel)
    · left; right
      simp only [signedPt_true] at hs
      exact eq_neg_of_add_eq_zero_left (by rw [← hs]; abel)

private lemma match_four_iff_signed_five {G : Type*} [AddCommGroup G]
    (P0 P1 P2 P3 P4 : G) :
    (((P0 + P1 + P2) = (P3 + P4) ∨ (P0 + P1 + P2) = -(P3 + P4)) ∨
     ((P0 + P1 - P2) = (P3 + P4) ∨ (P0 + P1 - P2) = -(P3 + P4)) ∨
     ((P0 - P1 + P2) = (P3 + P4) ∨ (P0 - P1 + P2) = -(P3 + P4)) ∨
     ((P0 - P1 - P2) = (P3 + P4) ∨ (P0 - P1 - P2) = -(P3 + P4))) ∨
    (((P0 + P1 + P2) = (P3 - P4) ∨ (P0 + P1 + P2) = -(P3 - P4)) ∨
     ((P0 + P1 - P2) = (P3 - P4) ∨ (P0 + P1 - P2) = -(P3 - P4)) ∨
     ((P0 - P1 + P2) = (P3 - P4) ∨ (P0 - P1 + P2) = -(P3 - P4)) ∨
     ((P0 - P1 - P2) = (P3 - P4) ∨ (P0 - P1 - P2) = -(P3 - P4))) ↔
      ∃ s0 s1 s2 s3 s4 : Bool,
        signedPt s0 P0 + signedPt s1 P1 + signedPt s2 P2 +
          signedPt s3 P3 + signedPt s4 P4 = 0 := by
  set A0 := P0 + P1 + P2
  set A1 := P0 + P1 - P2
  set A2 := P0 - P1 + P2
  set A3 := P0 - P1 - P2
  set B0 := P3 + P4
  set B1 := P3 - P4
  have hreorg :
      (((A0 = B0 ∨ A0 = -B0) ∨ (A1 = B0 ∨ A1 = -B0) ∨
        (A2 = B0 ∨ A2 = -B0) ∨ (A3 = B0 ∨ A3 = -B0)) ∨
       ((A0 = B1 ∨ A0 = -B1) ∨ (A1 = B1 ∨ A1 = -B1) ∨
        (A2 = B1 ∨ A2 = -B1) ∨ (A3 = B1 ∨ A3 = -B1))) ↔
      (((A0 = B0 ∨ A0 = -B0) ∨ (A0 = B1 ∨ A0 = -B1)) ∨
       ((A1 = B0 ∨ A1 = -B0) ∨ (A1 = B1 ∨ A1 = -B1)) ∨
       ((A2 = B0 ∨ A2 = -B0) ∨ (A2 = B1 ∨ A2 = -B1)) ∨
       ((A3 = B0 ∨ A3 = -B0) ∨ (A3 = B1 ∨ A3 = -B1))) := by tauto
  rw [hreorg, match_B_iff_signed_pair A0 P3 P4, match_B_iff_signed_pair A1 P3 P4,
    match_B_iff_signed_pair A2 P3 P4, match_B_iff_signed_pair A3 P3 P4]
  constructor
  · rintro (⟨s3, s4, h⟩ | ⟨s3, s4, h⟩ | ⟨s3, s4, h⟩ | ⟨s3, s4, h⟩)
    · exact ⟨true, true, true, s3, s4, by simpa [A0, sub_eq_add_neg, add_assoc] using h⟩
    · exact ⟨true, true, false, s3, s4, by simpa [A1, sub_eq_add_neg, add_assoc] using h⟩
    · exact ⟨true, false, true, s3, s4, by simpa [A2, sub_eq_add_neg, add_assoc] using h⟩
    · exact ⟨true, false, false, s3, s4, by simpa [A3, sub_eq_add_neg, add_assoc] using h⟩
  · rintro ⟨s0, s1, s2, s3, s4, h⟩
    have hnorm : ∃ t1 t2 t3 t4 : Bool,
        P0 + signedPt t1 P1 + signedPt t2 P2 + signedPt t3 P3 + signedPt t4 P4 = 0 := by
      cases s0
      · refine ⟨!s1, !s2, !s3, !s4, ?_⟩
        have hneg : -(signedPt false P0 + signedPt s1 P1 + signedPt s2 P2 +
            signedPt s3 P3 + signedPt s4 P4) = 0 := by rw [h, neg_zero]
        simp only [signedPt_false, neg_add, neg_neg, neg_signedPt] at hneg
        exact hneg
      · exact ⟨s1, s2, s3, s4, by simpa using h⟩
    obtain ⟨t1, t2, t3, t4, ht⟩ := hnorm
    cases t1 <;> cases t2
    · right; right; right
      exact ⟨t3, t4, by simpa [A3, sub_eq_add_neg, add_assoc] using ht⟩
    · right; right; left
      exact ⟨t3, t4, by simpa [A2, sub_eq_add_neg, add_assoc] using ht⟩
    · right; left
      exact ⟨t3, t4, by simpa [A1, sub_eq_add_neg, add_assoc] using ht⟩
    · left
      exact ⟨t3, t4, by simpa [A0, sub_eq_add_neg, add_assoc] using ht⟩

/-- **Main Unconditional Theorem**: On any short Weierstrass curve `shortCurve F a b` over any
field `F` with `(2 : F) ≠ 0`, and for ANY five nonsingular affine points `P0, ..., P4` on the
curve (with NO distinct-coordinate hypothesis, NO global discriminant hypothesis, and NO
algebraic closure assumption), the degree-normalized scalar S5 resultant vanishes if and only
if there exist signs `s0, ..., s4 : Bool` with `signedPt s0 P0 + ... + signedPt s4 P4 = 0`. -/
theorem S5evalFixed_eq_zero_iff_signed_sum {F : Type*} [Field F] [DecidableEq F]
    {a b x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 : F} (h2 : (2 : F) ≠ 0)
    (h0 : Affine.Nonsingular (shortCurve F a b) x0 y0)
    (h1 : Affine.Nonsingular (shortCurve F a b) x1 y1)
    (h2p : Affine.Nonsingular (shortCurve F a b) x2 y2)
    (h3 : Affine.Nonsingular (shortCurve F a b) x3 y3)
    (h4 : Affine.Nonsingular (shortCurve F a b) x4 y4) :
    let P0 : Affine.Point (shortCurve F a b) := Affine.Point.some x0 y0 h0
    let P1 : Affine.Point (shortCurve F a b) := Affine.Point.some x1 y1 h1
    let P2 : Affine.Point (shortCurve F a b) := Affine.Point.some x2 y2 h2p
    let P3 : Affine.Point (shortCurve F a b) := Affine.Point.some x3 y3 h3
    let P4 : Affine.Point (shortCurve F a b) := Affine.Point.some x4 y4 h4
    S5evalFixed a b x0 x1 x2 x3 x4 = 0 ↔
      ∃ s0 s1 s2 s3 s4 : Bool,
        signedPt s0 P0 + signedPt s1 P1 + signedPt s2 P2 +
          signedPt s3 P3 + signedPt s4 P4 = 0 := by
  intro P0 P1 P2 P3 P4
  obtain ⟨γ, hγ, hS4⟩ := S4poly_factor_unconditional h2 h0 h1 h2p
  obtain ⟨δ, hδ, hS3⟩ := S3poly_factor_unconditional h2 h3 h4
  set A0 := P0 + P1 + P2
  set A1 := P0 + P1 - P2
  set A2 := P0 - P1 + P2
  set A3 := P0 - P1 - P2
  set B0 := P3 + P4
  set B1 := P3 - P4
  set f : F[X] := C γ * ptFactor A0 * ptFactor A1 * ptFactor A2 * ptFactor A3
  have hf_deg : f.natDegree ≤ 4 := ptFactor4_natDegree_le γ A0 A1 A2 A3
  have hδ4 : δ ^ 4 ≠ 0 := pow_ne_zero 4 hδ
  rw [← match_four_iff_signed_five P0 P1 P2 P3 P4]
  change Polynomial.resultant (S4poly a b x0 x1 x2) (S3poly a b x3 x4) 4 2 = 0 ↔ _
  rw [hS4, hS3]
  change Polynomial.resultant f (C δ * ptFactor B0 * ptFactor B1) 4 2 = 0 ↔
    (((A0 = B0 ∨ A0 = -B0) ∨ (A1 = B0 ∨ A1 = -B0) ∨
      (A2 = B0 ∨ A2 = -B0) ∨ (A3 = B0 ∨ A3 = -B0)) ∨
     ((A0 = B1 ∨ A0 = -B1) ∨ (A1 = B1 ∨ A1 = -B1) ∨
      (A2 = B1 ∨ A2 = -B1) ∨ (A3 = B1 ∨ A3 = -B1)))
  cases hB0 : B0 with
  | zero =>
    cases hB1 : B1 with
    | zero =>
      simp only [ptFactor]
      rw [mul_one, mul_one, resultant_4_2_C, mul_eq_zero, or_iff_right hδ4, sq_eq_zero_iff,
        ptFactor4_coeff_four_eq_zero_iff hγ A0 A1 A2 A3]
      change _ ↔
        (((A0 = 0 ∨ A0 = -0) ∨ (A1 = 0 ∨ A1 = -0) ∨
          (A2 = 0 ∨ A2 = -0) ∨ (A3 = 0 ∨ A3 = -0)) ∨
         ((A0 = 0 ∨ A0 = -0) ∨ (A1 = 0 ∨ A1 = -0) ∨
          (A2 = 0 ∨ A2 = -0) ∨ (A3 = 0 ∨ A3 = -0)))
      simp [neg_zero]
    | some v1 w1 hv1 =>
      simp only [ptFactor]
      rw [mul_one, resultant_4_2_linear f hf_deg δ v1, mul_assoc, mul_eq_zero, or_iff_right hδ4,
        mul_eq_zero, ptFactor4_coeff_four_eq_zero_iff hγ A0 A1 A2 A3,
        ptFactor4_eval_eq_zero_iff hv1 hγ A0 A1 A2 A3]
      change _ ↔
        (((A0 = 0 ∨ A0 = -0) ∨ (A1 = 0 ∨ A1 = -0) ∨
          (A2 = 0 ∨ A2 = -0) ∨ (A3 = 0 ∨ A3 = -0)) ∨
         ((A0 = Affine.Point.some v1 w1 hv1 ∨ A0 = -Affine.Point.some v1 w1 hv1) ∨
          (A1 = Affine.Point.some v1 w1 hv1 ∨ A1 = -Affine.Point.some v1 w1 hv1) ∨
          (A2 = Affine.Point.some v1 w1 hv1 ∨ A2 = -Affine.Point.some v1 w1 hv1) ∨
          (A3 = Affine.Point.some v1 w1 hv1 ∨ A3 = -Affine.Point.some v1 w1 hv1)))
      simp [neg_zero]
  | some v0 w0 hv0 =>
    cases hB1 : B1 with
    | zero =>
      simp only [ptFactor]
      rw [mul_one, resultant_4_2_linear f hf_deg δ v0, mul_assoc, mul_eq_zero, or_iff_right hδ4,
        mul_eq_zero, ptFactor4_coeff_four_eq_zero_iff hγ A0 A1 A2 A3,
        ptFactor4_eval_eq_zero_iff hv0 hγ A0 A1 A2 A3]
      change _ ↔
        (((A0 = Affine.Point.some v0 w0 hv0 ∨ A0 = -Affine.Point.some v0 w0 hv0) ∨
          (A1 = Affine.Point.some v0 w0 hv0 ∨ A1 = -Affine.Point.some v0 w0 hv0) ∨
          (A2 = Affine.Point.some v0 w0 hv0 ∨ A2 = -Affine.Point.some v0 w0 hv0) ∨
          (A3 = Affine.Point.some v0 w0 hv0 ∨ A3 = -Affine.Point.some v0 w0 hv0)) ∨
         ((A0 = 0 ∨ A0 = -0) ∨ (A1 = 0 ∨ A1 = -0) ∨
          (A2 = 0 ∨ A2 = -0) ∨ (A3 = 0 ∨ A3 = -0)))
      simp only [neg_zero, or_self]
      tauto
    | some v1 w1 hv1 =>
      simp only [ptFactor]
      rw [resultant_4_2_quad f hf_deg δ v0 v1, mul_assoc, mul_eq_zero, or_iff_right hδ4,
        mul_eq_zero, ptFactor4_eval_eq_zero_iff hv0 hγ A0 A1 A2 A3,
        ptFactor4_eval_eq_zero_iff hv1 hγ A0 A1 A2 A3]

/-- **Repeated-last-pair corollary (`x3 = x4`)**: explicitly highlights that `S5evalFixed`
satisfies the unconditional signed-sum criterion when the last two points share the same
x-coordinate (whether `P4 = P3`, `P4 = -P3`, or `2 * P3 = 0`). -/
theorem S5evalFixed_repeated_last_pair_iff {F : Type*} [Field F] [DecidableEq F]
    {a b x0 y0 x1 y1 x2 y2 x3 y3 y4 : F} (h2 : (2 : F) ≠ 0)
    (h0 : Affine.Nonsingular (shortCurve F a b) x0 y0)
    (h1 : Affine.Nonsingular (shortCurve F a b) x1 y1)
    (h2p : Affine.Nonsingular (shortCurve F a b) x2 y2)
    (h3 : Affine.Nonsingular (shortCurve F a b) x3 y3)
    (h4 : Affine.Nonsingular (shortCurve F a b) x3 y4) :
    let P0 : Affine.Point (shortCurve F a b) := Affine.Point.some x0 y0 h0
    let P1 : Affine.Point (shortCurve F a b) := Affine.Point.some x1 y1 h1
    let P2 : Affine.Point (shortCurve F a b) := Affine.Point.some x2 y2 h2p
    let P3 : Affine.Point (shortCurve F a b) := Affine.Point.some x3 y3 h3
    let P4 : Affine.Point (shortCurve F a b) := Affine.Point.some x3 y4 h4
    S5evalFixed a b x0 x1 x2 x3 x3 = 0 ↔
      ∃ s0 s1 s2 s3 s4 : Bool,
        signedPt s0 P0 + signedPt s1 P1 + signedPt s2 P2 +
          signedPt s3 P3 + signedPt s4 P4 = 0 :=
  S5evalFixed_eq_zero_iff_signed_sum h2 h0 h1 h2p h3 h4

end S5Unconditional

/-!
# Part IV: Cross-Layer Synthesis (`T7617Synthesis`)

Explicit algebraic bridges unifying the three verified components of branch R1:
1. `ECDLP.SemaevFamily` (`T-7619` / `S-08345`),
2. `SemaevBridge` (`T-7620` / `S-08398`),
3. `S5Unconditional` (`T-7621` / `S-08413`).
-/

namespace T7617Synthesis

/-- The base `n = 0` multivariate Semaev polynomial `Semaev a b 0` evaluates identically to
both `SemaevBridge.S3eval` and `S5Unconditional.S3eval` over any commutative ring. -/
theorem Semaev_zero_eval_eq_S3eval {R : Type*} [CommRing R] (a b : R) (v : Fin 3 → R) :
    MvPolynomial.eval v (ECDLP.SemaevFamily.Semaev a b 0) =
      SemaevBridge.S3eval a b (v 0) (v 1) (v 2) ∧
    SemaevBridge.S3eval a b (v 0) (v 1) (v 2) =
      S5Unconditional.S3eval a b (v 0) (v 1) (v 2) := by
  constructor
  · rw [ECDLP.SemaevFamily.Semaev_zero_eval]
    unfold SemaevBridge.S3eval
    ring
  · unfold SemaevBridge.S3eval S5Unconditional.S3eval
    ring

/-- The univariate quadratic `S3` polynomials in `SemaevBridge` and `S5Unconditional` are
identical over any commutative ring. -/
theorem S3Poly_eq_S3poly {R : Type*} [CommRing R] (a b x y : R) :
    SemaevBridge.S3Poly a b x y = S5Unconditional.S3poly a b x y := by
  unfold SemaevBridge.S3Poly S5Unconditional.S3poly
  unfold SemaevBridge.pairA SemaevBridge.pairB SemaevBridge.pairC
  have hB : Polynomial.C (-2 * ((x + y) * (x * y + a) + 2 * b)) =
      -Polynomial.C (2 * ((x + y) * (x * y + a) + 2 * b)) := by
    rw [← map_neg]; congr 1; ring
  rw [hB]
  ring

/-- `SemaevChain` at level `n = 0` is identically the scalar `S3eval = 0` condition. -/
theorem SemaevChain_zero_iff_S3eval {R : Type*} [CommRing R] (a b : R) (v : Fin 3 → R) :
    ECDLP.SemaevFamily.SemaevChain a b 0 v ↔
      SemaevBridge.S3eval a b (v 0) (v 1) (v 2) = 0 := by
  change MvPolynomial.eval v (ECDLP.SemaevFamily.Semaev a b 0) = 0 ↔ _
  rw [(Semaev_zero_eval_eq_S3eval a b v).1]

/-- `SemaevChain` at level `n = 1` is equivalent to the existence of a common root `t`
of `S3eval(v 0, v 1, t)` and `S3eval(v 2, v 3, t)` over any commutative ring. -/
theorem SemaevChain_one_iff_exists_common_root {R : Type*} [CommRing R] (a b : R) (v : Fin 4 → R) :
    ECDLP.SemaevFamily.SemaevChain a b 1 v ↔
      ∃ t : R,
        SemaevBridge.S3eval a b (v 0) (v 1) t = 0 ∧
        SemaevBridge.S3eval a b (v 2) (v 3) t = 0 := by
  constructor
  · rintro ⟨t, ht1, ht2⟩
    refine ⟨t, ?_, ?_⟩
    · rw [SemaevChain_zero_iff_S3eval] at ht1
      simpa [ECDLP.SemaevFamily.embedLeft, Fin.snoc] using ht1
    · change MvPolynomial.eval ![v 2, v 3, t] (ECDLP.SemaevFamily.Semaev a b 0) = 0 at ht2
      rw [(Semaev_zero_eval_eq_S3eval a b ![v 2, v 3, t]).1] at ht2
      simpa using ht2
  · rintro ⟨t, ht1, ht2⟩
    refine ⟨t, ?_, ?_⟩
    · rw [SemaevChain_zero_iff_S3eval]
      simpa [ECDLP.SemaevFamily.embedLeft, Fin.snoc] using ht1
    · change MvPolynomial.eval ![v 2, v 3, t] (ECDLP.SemaevFamily.Semaev a b 0) = 0
      rw [(Semaev_zero_eval_eq_S3eval a b ![v 2, v 3, t]).1]
      simpa using ht2

/-- Over any algebraically closed field `K`, under `v 0 ≠ v 1` and `v 2 ≠ v 3`,
`SemaevBridge.S4eval = 0` holds if and only if `ECDLP.SemaevFamily.SemaevChain a b 1 v` holds. -/
theorem S4_eq_zero_iff_SemaevChain_one {K : Type*} [Field K] [IsAlgClosed K]
    (a b : K) (v : Fin 4 → K) (h01 : v 0 ≠ v 1) (h23 : v 2 ≠ v 3) :
    SemaevBridge.S4eval a b (v 0) (v 1) (v 2) (v 3) = 0 ↔
      ECDLP.SemaevFamily.SemaevChain a b 1 v := by
  rw [SemaevBridge.S4_eq_zero_iff_common_root a b (v 0) (v 1) (v 2) (v 3) h01 h23,
    SemaevChain_one_iff_exists_common_root]

/-- `SemaevChain` at level `n = 2` is equivalent to the existence of intermediate roots `s, t`
linking `(v 0, v 1) -> s`, `(v 2, t) -> s`, and `(v 3, v 4) -> t` over any commutative ring. -/
theorem SemaevChain_two_iff_exists_pair {R : Type*} [CommRing R] (a b : R) (v : Fin 5 → R) :
    ECDLP.SemaevFamily.SemaevChain a b 2 v ↔
      ∃ s t : R,
        SemaevBridge.S3eval a b (v 0) (v 1) s = 0 ∧
        SemaevBridge.S3eval a b (v 2) t s = 0 ∧
        SemaevBridge.S3eval a b (v 3) (v 4) t = 0 := by
  constructor
  · rintro ⟨t, ht1, ht2⟩
    rw [SemaevChain_one_iff_exists_common_root] at ht1
    rcases ht1 with ⟨s, hs1, hs2⟩
    refine ⟨s, t, ?_, ?_, ?_⟩
    · simpa [ECDLP.SemaevFamily.embedLeft, Fin.snoc] using hs1
    · simpa [ECDLP.SemaevFamily.embedLeft, Fin.snoc] using hs2
    · change MvPolynomial.eval ![v 3, v 4, t] (ECDLP.SemaevFamily.Semaev a b 0) = 0 at ht2
      rw [(Semaev_zero_eval_eq_S3eval a b ![v 3, v 4, t]).1] at ht2
      simpa using ht2
  · rintro ⟨s, t, hs1, hs2, ht2⟩
    refine ⟨t, ?_, ?_⟩
    · rw [SemaevChain_one_iff_exists_common_root]
      refine ⟨s, ?_, ?_⟩
      · simpa [ECDLP.SemaevFamily.embedLeft, Fin.snoc] using hs1
      · simpa [ECDLP.SemaevFamily.embedLeft, Fin.snoc] using hs2
    · change MvPolynomial.eval ![v 3, v 4, t] (ECDLP.SemaevFamily.Semaev a b 0) = 0
      rw [(Semaev_zero_eval_eq_S3eval a b ![v 3, v 4, t]).1]
      simpa using ht2

/-- Over any algebraically closed field `K`, under the explicit degree-preservation hypotheses,
`SemaevBridge.S5eval = 0` holds if and only if `ECDLP.SemaevFamily.SemaevChain a b 2 v` holds. -/
theorem S5_eq_zero_iff_SemaevChain_two {K : Type*} [Field K] [IsAlgClosed K]
    (a b : K) (v : Fin 5 → K)
    (h01 : v 0 ≠ v 1) (h34 : v 3 ≠ v 4)
    (hS012 : SemaevBridge.S3eval a b (v 0) (v 1) (v 2) ≠ 0)
    (hS234 : SemaevBridge.S3eval a b (v 2) (v 3) (v 4) ≠ 0) :
    SemaevBridge.S5eval a b (v 0) (v 1) (v 2) (v 3) (v 4) = 0 ↔
      ECDLP.SemaevFamily.SemaevChain a b 2 v := by
  rw [SemaevBridge.S5_eq_zero_iff_common_root_chain a b
    (v 0) (v 1) (v 2) (v 3) (v 4) h01 h34 hS012 hS234,
    SemaevChain_two_iff_exists_pair]

/-- Unified packaging theorem over any field `F` with `(2 : F) ≠ 0`: simultaneously gives
(1) uniform per-variable degree bounds `degreeOf i ≤ 2^(n+1)`,
(2) uniform total degree bounds `totalDegree ≤ (n+2)*2^(n+1)`,
(3) recursive `SemaevChain → eval = 0` for all `n`, and
(4) the completely unconditional signed-sum iff for the degree-normalized `S5` resultant
(including repeated-last-pair and 2-torsion degeneracies). -/
theorem T7617_unified_summary {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (a b : F)
    (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 : F)
    (h0 : WeierstrassCurve.Affine.Nonsingular (S5Unconditional.shortCurve F a b) x0 y0)
    (h1 : WeierstrassCurve.Affine.Nonsingular (S5Unconditional.shortCurve F a b) x1 y1)
    (h2p : WeierstrassCurve.Affine.Nonsingular (S5Unconditional.shortCurve F a b) x2 y2)
    (h3 : WeierstrassCurve.Affine.Nonsingular (S5Unconditional.shortCurve F a b) x3 y3)
    (h4 : WeierstrassCurve.Affine.Nonsingular (S5Unconditional.shortCurve F a b) x4 y4) :
    (∀ (n : ℕ) (i : Fin (n + 3)),
      (ECDLP.SemaevFamily.Semaev a b n).degreeOf i ≤ 2 ^ (n + 1)) ∧
    (∀ (n : ℕ),
      (ECDLP.SemaevFamily.Semaev a b n).totalDegree ≤ (n + 2) * 2 ^ (n + 1)) ∧
    (∀ (n : ℕ) (v : Fin (n + 3) → F),
      ECDLP.SemaevFamily.SemaevChain a b n v →
        MvPolynomial.eval v (ECDLP.SemaevFamily.Semaev a b n) = 0) ∧
    (S5Unconditional.S5evalFixed a b x0 x1 x2 x3 x4 = 0 ↔
      ∃ s0 s1 s2 s3 s4 : Bool,
        S5Unconditional.signedPt s0 (WeierstrassCurve.Affine.Point.some x0 y0 h0) +
        S5Unconditional.signedPt s1 (WeierstrassCurve.Affine.Point.some x1 y1 h1) +
        S5Unconditional.signedPt s2 (WeierstrassCurve.Affine.Point.some x2 y2 h2p) +
        S5Unconditional.signedPt s3 (WeierstrassCurve.Affine.Point.some x3 y3 h3) +
        S5Unconditional.signedPt s4 (WeierstrassCurve.Affine.Point.some x4 y4 h4) = 0) :=
  ⟨fun n i => ECDLP.SemaevFamily.Semaev_degreeOf_le a b n i,
   fun n => ECDLP.SemaevFamily.Semaev_totalDegree_le a b n,
   fun n v hv => ECDLP.SemaevFamily.Semaev_eval_eq_zero_of_chain a b n v hv,
   S5Unconditional.S5evalFixed_eq_zero_iff_signed_sum h2 a b
     x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 h0 h1 h2p h3 h4⟩

end T7617Synthesis
