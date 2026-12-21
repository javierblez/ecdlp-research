import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic

/-!
# Finite-Field Frobenius Field-Equation Reduction (`X^q - X`),
# Multivariate Reduced-Degree Vanishing Uniqueness, & `q^n` Evaluation Dimension

Standalone Lean 4 + Mathlib formalization for T-2686 (D-10), building on
S-01602 (Macaulay/Sylvester resultant degree bounds).

Formalizes over any finite field `F` of cardinality `q = Fintype.card F`:
1. **Univariate Frobenius reduction**: `a ^ q = a` for all `a : F`,
   field polynomial `frobPoly F = X ^ q - X` (monic, degree `q`, vanishes on all `F`),
   evaluation invariance `f.eval a = (f %ₘ frobPoly F).eval a`,
   reducedness `f %ₘ frobPoly F ∈ Polynomial.degreeLT F q`,
   reduced vanishing theorem (`f ∈ degreeLT F q` and `∀ a, f.eval a = 0` ⇒ `f = 0`),
   uniqueness of the reduced representative modulo `frobPoly F`, and
   `frobPoly F ∣ f ↔ ∀ a : F, f.eval a = 0`.
2. **Univariate Lagrange isomorphism & dimension `q`**:
   explicit Lagrange basis polynomials in `Polynomial.degreeLT F q`,
   exact `F`-linear equivalence `Polynomial.degreeLT F q ≃ₗ[F] (F → F)`,
   and `Module.finrank F (Polynomial.degreeLT F q) = q`.
3. **Inductive multivariate reduced-degree vanishing**:
   for `f : MvPolynomial (Fin n) F`, if `f.degreeOf i < q` for every `i : Fin n`
   and `MvPolynomial.eval x f = 0` for every `x : Fin n → F`, then `f = 0`
   (proved by induction on `n` via `MvPolynomial.finSuccEquiv`).
4. **Multivariate Lagrange isomorphism & exact `q^n` dimension barrier**:
   explicit tensor-product Lagrange interpolants in
   `mvReducedSubmodule F n = {f | ∀ i, f.degreeOf i < q}`,
   exact `F`-linear equivalence `mvReducedSubmodule F n ≃ₗ[F] ((Fin n → F) → F)`,
   `Fintype.card (Fin n → F) = q ^ n`, and
   `Module.finrank F (mvReducedSubmodule F n) = Module.finrank F ((Fin n → F) → F) = q ^ n`.

Strictly uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
No `o(√r)` or wall-clock claims are made.
-/

namespace FrobeniusReduction

open Polynomial Finset

/-! ## Part 1: Univariate Frobenius field-equation reduction (`X^q - X`) -/

section UnivariateFrobenius

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The Frobenius field polynomial `X^q - X` over a finite field `F` of cardinality `q`. -/
noncomputable def frobPoly : Polynomial F :=
  X ^ Fintype.card F - X

/-- Frobenius identity in any finite field: `a ^ q = a` for all `a : F`. -/
theorem frobenius_identity (a : F) : a ^ Fintype.card F = a :=
  FiniteField.pow_card a

theorem card_gt_one : 1 < Fintype.card F :=
  Fintype.one_lt_card

theorem frobPoly_eval (a : F) : (frobPoly F).eval a = 0 := by
  unfold frobPoly
  simp [frobenius_identity F a]

theorem frobPoly_monic : (frobPoly F).Monic := by
  unfold frobPoly
  have hlt : (X : Polynomial F).degree < (X ^ Fintype.card F : Polynomial F).degree := by
    rw [degree_X, degree_X_pow]
    exact_mod_cast card_gt_one F
  exact (monic_X_pow (Fintype.card F)).sub_of_left hlt

theorem frobPoly_natDegree : (frobPoly F).natDegree = Fintype.card F := by
  unfold frobPoly
  have hlt : (X : Polynomial F).natDegree < (X ^ Fintype.card F : Polynomial F).natDegree := by
    rw [natDegree_X, natDegree_X_pow]
    exact card_gt_one F
  rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

theorem frobPoly_degree : (frobPoly F).degree = (Fintype.card F : WithBot ℕ) := by
  rw [degree_eq_natDegree (frobPoly_monic F).ne_zero, frobPoly_natDegree F]

/-- Evaluation invariance modulo `X^q - X`: `f.eval a = (f %ₘ (X^q - X)).eval a`. -/
theorem eval_modByMonic_frobPoly (f : Polynomial F) (a : F) :
    f.eval a = (f %ₘ frobPoly F).eval a := by
  have hdiv : f %ₘ frobPoly F + frobPoly F * (f /ₘ frobPoly F) = f :=
    modByMonic_add_div f (frobPoly F)
  conv_lhs => rw [← hdiv]
  simp [frobPoly_eval F a]

/-- The remainder `f %ₘ (X^q - X)` lies in `Polynomial.degreeLT F q` (`f = 0 ∨ natDegree f < q`). -/
theorem modByMonic_frobPoly_mem_degreeLT (f : Polynomial F) :
    f %ₘ frobPoly F ∈ Polynomial.degreeLT F (Fintype.card F) := by
  rw [Polynomial.mem_degreeLT]
  have hlt : (f %ₘ frobPoly F).degree < (frobPoly F).degree :=
    degree_modByMonic_lt f (frobPoly_monic F)
  rwa [frobPoly_degree F] at hlt

/-- Reduced-degree phrasing: `f %ₘ frobPoly F = 0 ∨ natDegree (f %ₘ frobPoly F) < q`. -/
theorem modByMonic_frobPoly_reduced (f : Polynomial F) :
    f %ₘ frobPoly F = 0 ∨ (f %ₘ frobPoly F).natDegree < Fintype.card F := by
  have hmem := modByMonic_frobPoly_mem_degreeLT F f
  rw [Polynomial.mem_degreeLT] at hmem
  by_cases h0 : f %ₘ frobPoly F = 0
  · exact Or.inl h0
  · right
    rw [degree_eq_natDegree h0] at hmem
    exact_mod_cast hmem

/-- Univariate reduced-degree vanishing theorem: if `f ∈ degreeLT F q` vanishes at every
    point of `F`, then `f = 0`. -/
theorem univariate_reduced_vanishing {f : Polynomial F}
    (hdeg : f ∈ Polynomial.degreeLT F (Fintype.card F))
    (hzero : ∀ a : F, f.eval a = 0) :
    f = 0 := by
  by_contra hne
  rw [Polynomial.mem_degreeLT, degree_eq_natDegree hne] at hdeg
  have hnat : f.natDegree < Fintype.card F := by exact_mod_cast hdeg
  have hsub : (Finset.univ : Finset F) ⊆ f.roots.toFinset := by
    intro a _
    rw [Multiset.mem_toFinset, mem_roots hne]
    exact hzero a
  have hcard1 : Fintype.card F ≤ f.roots.toFinset.card := by
    simpa using Finset.card_le_card hsub
  have hcard2 : f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le _
  have hcard3 : f.roots.card ≤ f.natDegree := Polynomial.card_roots' f
  omega

/-- Reduced representative uniqueness modulo `X^q - X`. -/
theorem reduced_rep_unique {f g : Polynomial F}
    (hdeg : g ∈ Polynomial.degreeLT F (Fintype.card F))
    (heval : ∀ a : F, g.eval a = f.eval a) :
    g = f %ₘ frobPoly F := by
  have hsub_mem : g - f %ₘ frobPoly F ∈ Polynomial.degreeLT F (Fintype.card F) :=
    (Polynomial.degreeLT F (Fintype.card F)).sub_mem hdeg (modByMonic_frobPoly_mem_degreeLT F f)
  have hsub_zero : ∀ a : F, (g - f %ₘ frobPoly F).eval a = 0 := by
    intro a
    rw [eval_sub, heval a, eval_modByMonic_frobPoly F f a, sub_self]
  exact sub_eq_zero.mp (univariate_reduced_vanishing F hsub_mem hsub_zero)

/-- Exact divisibility characterization: `(X^q - X) ∣ f ↔ ∀ a : F, f.eval a = 0`. -/
theorem frobPoly_dvd_iff (f : Polynomial F) :
    frobPoly F ∣ f ↔ ∀ a : F, f.eval a = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ a
    simp [frobPoly_eval F a]
  · intro hall
    have hrem_zero : f %ₘ frobPoly F = 0 := by
      have h := reduced_rep_unique F (Polynomial.degreeLT F (Fintype.card F)).zero_mem
        (f := f) (fun a => by simp [hall a])
      exact h.symm
    exact (modByMonic_eq_zero_iff_dvd (frobPoly_monic F)).mp hrem_zero

end UnivariateFrobenius

/-! ## Part 2: Univariate Lagrange interpolation isomorphism & exact dimension `q` -/

section UnivariateLagrange

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- Explicit Lagrange indicator basis polynomial for point `a ∈ F`. -/
noncomputable def lagrangeBasis (a : F) : Polynomial F :=
  ∏ b ∈ (Finset.univ : Finset F).erase a, C (a - b)⁻¹ * (X - C b)

theorem lagrangeBasis_eval_self (a : F) : (lagrangeBasis F a).eval a = 1 := by
  unfold lagrangeBasis
  rw [eval_prod]
  refine Finset.prod_eq_one ?_
  intro b hb
  have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
  simp [inv_mul_cancel₀ hsub]

theorem lagrangeBasis_eval_ne {a c : F} (h : c ≠ a) : (lagrangeBasis F a).eval c = 0 := by
  unfold lagrangeBasis
  rw [eval_prod]
  refine Finset.prod_eq_zero (i := c) ?_ ?_
  · exact Finset.mem_erase.mpr ⟨h, Finset.mem_univ c⟩
  · simp

theorem lagrangeBasis_mem_degreeLT (a : F) :
    lagrangeBasis F a ∈ Polynomial.degreeLT F (Fintype.card F) := by
  rw [Polynomial.mem_degreeLT]
  unfold lagrangeBasis
  let s : Finset F := (Finset.univ : Finset F).erase a
  let g : F → Polynomial F := fun b => C (a - b)⁻¹ * (X - C b)
  change (∏ b ∈ s, g b).degree < (Fintype.card F : WithBot ℕ)
  have hdeg_le : (∏ b ∈ s, g b).natDegree ≤ ∑ b ∈ s, (g b).natDegree :=
    natDegree_prod_le s g
  have hterm : ∀ b ∈ s, (g b).natDegree ≤ 1 := by
    intro b _
    calc
      (C (a - b)⁻¹ * (X - C b)).natDegree
        ≤ (C (a - b)⁻¹).natDegree + (X - C b).natDegree := natDegree_mul_le
      _ ≤ 0 + 1 := Nat.add_le_add (by simp) (natDegree_X_sub_C b).le
      _ = 1 := by omega
  have hsum : ∑ b ∈ s, (g b).natDegree ≤ s.card := by
    calc
      ∑ b ∈ s, (g b).natDegree ≤ ∑ _b ∈ s, 1 := Finset.sum_le_sum hterm
      _ = s.card := by simp
  have hcard : s.card = Fintype.card F - 1 := by
    dsimp [s]
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  have hnat_lt : (∏ b ∈ s, g b).natDegree < Fintype.card F := by
    have hpos : 0 < Fintype.card F := Fintype.card_pos
    omega
  by_cases hz : ∏ b ∈ s, g b = 0
  · rw [hz, degree_zero]; exact WithBot.bot_lt_coe _
  · rw [degree_eq_natDegree hz]; exact_mod_cast hnat_lt

/-- Explicit univariate Lagrange interpolant of `φ : F → F`. -/
noncomputable def lagrangeInterp (φ : F → F) : Polynomial F :=
  ∑ a : F, C (φ a) * lagrangeBasis F a

theorem lagrangeInterp_mem_degreeLT (φ : F → F) :
    lagrangeInterp F φ ∈ Polynomial.degreeLT F (Fintype.card F) := by
  unfold lagrangeInterp
  refine Submodule.sum_mem _ ?_
  intro a _
  have hsmul : C (φ a) * lagrangeBasis F a = φ a • lagrangeBasis F a := by
    rw [Polynomial.smul_eq_C_mul]
  rw [hsmul]
  exact (Polynomial.degreeLT F (Fintype.card F)).smul_mem (φ a) (lagrangeBasis_mem_degreeLT F a)

theorem lagrangeInterp_eval (φ : F → F) (c : F) :
    (lagrangeInterp F φ).eval c = φ c := by
  unfold lagrangeInterp
  rw [← coe_evalRingHom, map_sum]
  rw [Finset.sum_eq_single c]
  · simp [coe_evalRingHom, lagrangeBasis_eval_self F c]
  · intro a _ hac
    simp [coe_evalRingHom, lagrangeBasis_eval_ne F hac.symm]
  · intro hnot; exact absurd (Finset.mem_univ c) hnot

/-- Exact `F`-linear evaluation isomorphism `degreeLT F q ≃ₗ[F] (F → F)`. -/
noncomputable def reducedPolyEquiv :
    Polynomial.degreeLT F (Fintype.card F) ≃ₗ[F] (F → F) where
  toFun f a := f.1.eval a
  map_add' f g := by funext a; simp
  map_smul' c f := by funext a; simp [Polynomial.smul_eq_C_mul]
  invFun φ := ⟨lagrangeInterp F φ, lagrangeInterp_mem_degreeLT F φ⟩
  left_inv f := by
    ext1
    have hsub_mem : lagrangeInterp F (fun a => f.1.eval a) - f.1 ∈
        Polynomial.degreeLT F (Fintype.card F) :=
      (Polynomial.degreeLT F (Fintype.card F)).sub_mem
        (lagrangeInterp_mem_degreeLT F _) f.2
    have hsub_zero : ∀ a : F, (lagrangeInterp F (fun a => f.1.eval a) - f.1).eval a = 0 := by
      intro a
      rw [eval_sub, lagrangeInterp_eval F _ a, sub_self]
    exact sub_eq_zero.mp (univariate_reduced_vanishing F hsub_mem hsub_zero)
  right_inv φ := by
    funext c
    exact lagrangeInterp_eval F φ c

/-- Exact dimension of the reduced univariate polynomial space: `finrank F (degreeLT F q) = q`. -/
theorem reducedPoly_finrank :
    Module.finrank F (Polynomial.degreeLT F (Fintype.card F)) = Fintype.card F := by
  rw [(reducedPolyEquiv F).finrank_eq, Module.finrank_pi]

end UnivariateLagrange

/-! ## Part 3: Inductive multivariate reduced-degree vanishing theorem -/

section MultivariateVanishing

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

private lemma coeff_coeff_finSucc {n : ℕ} (f : MvPolynomial (Fin (n + 1)) F)
    (k : ℕ) (s : Fin n →₀ ℕ) :
    ((MvPolynomial.finSuccEquiv F n f).coeff k).coeff s = f.coeff (Finsupp.cons k s) := by
  induction f using MvPolynomial.induction_on generalizing k s with
  | C c =>
    have h1 : MvPolynomial.finSuccEquiv F n (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) :=
      (MvPolynomial.finSuccEquiv F n).commutes c
    rw [h1, Polynomial.coeff_C, MvPolynomial.coeff_C]
    by_cases hk : k = 0
    · subst hk
      rw [ite_eq_left rfl, MvPolynomial.coeff_C]
      by_cases hs : s = 0
      · subst hs; simp
      · have hne : (0 : Fin (n + 1) →₀ ℕ) ≠ Finsupp.cons 0 s := by
          intro h
          apply hs
          ext j
          have := congrArg (fun m : Fin (n + 1) →₀ ℕ => m j.succ) h
          simpa using this.symm
        rw [ite_eq_right (Ne.symm hs), ite_eq_right hne]
    · rw [ite_eq_right hk, MvPolynomial.coeff_zero]
      have hne : (0 : Fin (n + 1) →₀ ℕ) ≠ Finsupp.cons k s := by
        intro h
        apply hk
        have := congrArg (fun m : Fin (n + 1) →₀ ℕ => m 0) h
        simpa using this.symm
      rw [ite_eq_right hne]
      simp
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq]
  | mul_X p i ih =>
    rw [map_mul]
    cases i using Fin.cases with
    | zero =>
      have hx0 : MvPolynomial.finSuccEquiv F n (MvPolynomial.X 0) = Polynomial.X := by
        simp [MvPolynomial.finSuccEquiv_X_zero]
      rw [hx0]
      cases k with
      | zero =>
        rw [Polynomial.coeff_mul_X_zero, MvPolynomial.coeff_zero, MvPolynomial.coeff_mul_X']
        have hnot : (0 : Fin (n + 1)) ∉ (Finsupp.cons 0 s).support := by
          simp
        rw [ite_eq_right hnot]
        simp
      | succ k =>
        rw [Polynomial.coeff_mul_X, ih k s, MvPolynomial.coeff_mul_X']
        have hmem : (0 : Fin (n + 1)) ∈ (Finsupp.cons (k + 1) s).support := by
          simp
        rw [ite_eq_left hmem]
        congr 1
        ext j
        cases j using Fin.cases with
        | zero => simp
        | succ j => simp
    | succ j =>
      have hxj : MvPolynomial.finSuccEquiv F n (MvPolynomial.X j.succ) =
          Polynomial.C (MvPolynomial.X j) := by
        simp [MvPolynomial.finSuccEquiv_X_succ]
      rw [hxj, Polynomial.coeff_mul_C, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
      by_cases hmem : j ∈ s.support
      · have hmem' : j.succ ∈ (Finsupp.cons k s).support := by
          simpa using hmem
        rw [ite_eq_left hmem, ite_eq_left hmem', ih k (s - Finsupp.single j 1)]
        congr 1
        ext t
        cases t using Fin.cases with
        | zero => simp
        | succ u => simp [Finsupp.single_apply]
      · have hnot' : j.succ ∉ (Finsupp.cons k s).support := by
          simpa using hmem
        rw [ite_eq_right hmem, ite_eq_right hnot']

/-- Degree of every coefficient of `finSuccEquiv F n f` in variable `j` is bounded by
    `f.degreeOf j.succ`. -/
private lemma degreeOf_coeff_finSuccEquiv_le {n : ℕ} (f : MvPolynomial (Fin (n + 1)) F)
    (k : ℕ) (j : Fin n) :
    ((MvPolynomial.finSuccEquiv F n f).coeff k).degreeOf j ≤ f.degreeOf j.succ := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le ?_
  intro s hs
  have hmem : Finsupp.cons k s ∈ f.support := by
    have hcoeff := coeff_coeff_finSucc F f k s
    rw [MvPolynomial.mem_support_iff] at hs ⊢
    rwa [← hcoeff]
  have hval : s j = (Finsupp.cons k s : Fin (n + 1) →₀ ℕ) j.succ := by
    simp
  rw [hval]
  exact Finset.le_sup (f := fun m => m j.succ) hmem

/-- Inductive multivariate reduced-degree vanishing theorem:
    if `f : MvPolynomial (Fin n) F` has `f.degreeOf i < |F|` for every `i : Fin n`
    and vanishes on all points `x : Fin n → F`, then `f = 0`. -/
theorem mv_reduced_vanishing :
    ∀ {n : ℕ} (f : MvPolynomial (Fin n) F),
      (∀ i : Fin n, f.degreeOf i < Fintype.card F) →
      (∀ x : Fin n → F, MvPolynomial.eval x f = 0) →
      f = 0
  | 0, f, _, hzero => by
    have hconst : f = MvPolynomial.C (f.coeff 0) := by
      ext d
      have hd : d = 0 := Subsingleton.elim d 0
      subst hd
      simp
    have hc0 : f.coeff 0 = 0 := by
      have h := hzero Fin.elim0
      rw [hconst, MvPolynomial.eval_C] at h
      exact h
    rw [hconst, hc0, map_zero]
  | n + 1, f, hdeg, hzero => by
    let g : Polynomial (MvPolynomial (Fin n) F) := MvPolynomial.finSuccEquiv F n f
    have hg_deg : g.natDegree < Fintype.card F := by
      have h1 : g.natDegree = f.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv f
      rw [h1]
      exact hdeg 0
    have hcoeff_zero : ∀ k : ℕ, g.coeff k = 0 := by
      intro k
      refine mv_reduced_vanishing (g.coeff k) ?_ ?_
      · intro j
        exact (degreeOf_coeff_finSuccEquiv_le F f k j).trans_lt (hdeg j.succ)
      · intro x'
        let px : Polynomial F := g.map (MvPolynomial.eval x')
        have hpx_mem : px ∈ Polynomial.degreeLT F (Fintype.card F) := by
          rw [Polynomial.mem_degreeLT]
          by_cases hz : px = 0
          · rw [hz, degree_zero]; exact WithBot.bot_lt_coe _
          · rw [degree_eq_natDegree hz]
            have hle : px.natDegree ≤ g.natDegree := Polynomial.natDegree_map_le
            exact_mod_cast (hle.trans_lt hg_deg)
        have hpx_eval : ∀ a : F, px.eval a = 0 := by
          intro a
          have hev : px.eval a = MvPolynomial.eval (Fin.cons a x') f := by
            dsimp [px, g]
            rw [← MvPolynomial.eval_eq_eval_mv_eval']
          rw [hev]
          exact hzero (Fin.cons a x')
        have hpx0 : px = 0 := univariate_reduced_vanishing F hpx_mem hpx_eval
        have hc := congrArg (fun p : Polynomial F => p.coeff k) hpx0
        simpa [px, Polynomial.coeff_map] using hc
    have hg0 : g = 0 := by
      ext k
      simp [hcoeff_zero k]
    exact (MvPolynomial.finSuccEquiv F n).injective (by simpa [g] using hg0)

/-- Uniqueness of reduced-degree multivariate representatives:
    two polynomials with all variable degrees `< q` agreeing on `F^n` are identical. -/
theorem mv_reduced_unique {n : ℕ} {f g : MvPolynomial (Fin n) F}
    (hf : ∀ i : Fin n, f.degreeOf i < Fintype.card F)
    (hg : ∀ i : Fin n, g.degreeOf i < Fintype.card F)
    (heval : ∀ x : Fin n → F, MvPolynomial.eval x f = MvPolynomial.eval x g) :
    f = g := by
  refine sub_eq_zero.mp (mv_reduced_vanishing F (f - g) ?_ ?_)
  · intro i
    have hle : (f - g).degreeOf i ≤ max (f.degreeOf i) (g.degreeOf i) := by
      rw [sub_eq_add_neg]
      exact (MvPolynomial.degreeOf_add_le i f (-g)).trans (by simp [MvPolynomial.degreeOf_neg])
    exact hle.trans_lt (max_lt (hf i) (hg i))
  · intro x
    simp [heval x]

end MultivariateVanishing

/-! ## Part 4: Multivariate Lagrange isomorphism & exact `q^n` dimension barrier -/

section MultivariateDimension

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- Submodule of multivariate polynomials in `n` variables with every variable degree `< q`. -/
def mvReducedSubmodule (n : ℕ) : Submodule F (MvPolynomial (Fin n) F) where
  carrier := {f | ∀ i : Fin n, f.degreeOf i < Fintype.card F}
  zero_mem' := fun i => by simp [Fintype.card_pos]
  add_mem' := fun hf hg i =>
    (MvPolynomial.degreeOf_add_le i _ _).trans_lt (max_lt (hf i) (hg i))
  smul_mem' := fun c f hf i => by
    have hle : (c • f).degreeOf i ≤ f.degreeOf i := by
      rw [MvPolynomial.smul_eq_C_mul]
      exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by simp)
    exact hle.trans_lt (hf i)

/-- Single-variable Lagrange basis lifted into `MvPolynomial (Fin n) F`. -/
noncomputable def mvLagrangeFactor {n : ℕ} (i : Fin n) (a : F) : MvPolynomial (Fin n) F :=
  Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i) (lagrangeBasis F a)

theorem mvLagrangeFactor_eval {n : ℕ} (i : Fin n) (a : F) (y : Fin n → F) :
    MvPolynomial.eval y (mvLagrangeFactor F i a) = (lagrangeBasis F a).eval (y i) := by
  unfold mvLagrangeFactor
  have hhom := Polynomial.hom_eval₂ (lagrangeBasis F a) (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
    (MvPolynomial.eval y) (MvPolynomial.X i)
  have hcomp : (MvPolynomial.eval y).comp (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) =
      RingHom.id F := by
    ext c; simp
  rw [hhom, hcomp, MvPolynomial.eval_X, Polynomial.eval₂_id]

private lemma degreeOf_sum_le_of_forall {n : ℕ} {α : Type*} (s : Finset α)
    (g : α → MvPolynomial (Fin n) F) (j : Fin n) (d : ℕ)
    (hg : ∀ a ∈ s, (g a).degreeOf j ≤ d) :
    (∑ a ∈ s, g a).degreeOf j ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (MvPolynomial.degreeOf_add_le j _ _).trans (max_le ?_ ?_)
    · exact hg a (Finset.mem_insert_self a s)
    · exact ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))

private lemma degreeOf_eval₂_X_le {n : ℕ} (i j : Fin n) (p : Polynomial F) :
    (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i) p).degreeOf j ≤
      if j = i then p.natDegree else 0 := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine degreeOf_sum_le_of_forall F (Finset.range (p.natDegree + 1)) _ j _ ?_
  intro k hk
  have hkle : k ≤ p.natDegree := by
    have := Finset.mem_range.mp hk; omega
  have hmul : (MvPolynomial.C (p.coeff k) * MvPolynomial.X i ^ k).degreeOf j ≤
      (MvPolynomial.C (p.coeff k) : MvPolynomial (Fin n) F).degreeOf j +
      (MvPolynomial.X i ^ k : MvPolynomial (Fin n) F).degreeOf j :=
    MvPolynomial.degreeOf_mul_le j _ _
  have hpow := MvPolynomial.degreeOf_pow_le j (MvPolynomial.X i : MvPolynomial (Fin n) F) k
  have hc0 : (MvPolynomial.C (p.coeff k) : MvPolynomial (Fin n) F).degreeOf j = 0 := by simp
  by_cases hji : j = i
  · subst hji
    simp only [ite_true]
    have hx1 : (MvPolynomial.X j : MvPolynomial (Fin n) F).degreeOf j ≤ 1 := by
      simp
    nlinarith
  · simp only [hji, ite_false]
    have hx0 : (MvPolynomial.X i : MvPolynomial (Fin n) F).degreeOf j = 0 := by
      rw [MvPolynomial.degreeOf_X, ite_eq_right hji]
    nlinarith

/-- Multivariate Lagrange basis polynomial `∏_{i} L_{x_i}(X_i)`. -/
noncomputable def mvLagrangeBasis {n : ℕ} (x : Fin n → F) : MvPolynomial (Fin n) F :=
  ∏ i : Fin n, mvLagrangeFactor F i (x i)

theorem mvLagrangeBasis_eval_self {n : ℕ} (x : Fin n → F) :
    MvPolynomial.eval x (mvLagrangeBasis F x) = 1 := by
  unfold mvLagrangeBasis
  rw [map_prod]
  refine Finset.prod_eq_one ?_
  intro i _
  rw [mvLagrangeFactor_eval F i (x i) x, lagrangeBasis_eval_self F (x i)]

theorem mvLagrangeBasis_eval_ne {n : ℕ} {x y : Fin n → F} (h : y ≠ x) :
    MvPolynomial.eval y (mvLagrangeBasis F x) = 0 := by
  have hex : ∃ i : Fin n, y i ≠ x i := by
    by_contra hall
    push Not at hall
    exact h (funext hall)
  rcases hex with ⟨i, hi⟩
  unfold mvLagrangeBasis
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [mvLagrangeFactor_eval F i (x i) y, lagrangeBasis_eval_ne F hi]

theorem mvLagrangeBasis_mem_reduced {n : ℕ} (x : Fin n → F) :
    mvLagrangeBasis F x ∈ mvReducedSubmodule F n := by
  intro j
  unfold mvLagrangeBasis
  have hprod : (∏ i : Fin n, mvLagrangeFactor F i (x i)).degreeOf j ≤
      ∑ i : Fin n, (mvLagrangeFactor F i (x i)).degreeOf j :=
    MvPolynomial.degreeOf_prod_le j _ _
  have hsum_eq : ∑ i : Fin n, (mvLagrangeFactor F i (x i)).degreeOf j =
      (mvLagrangeFactor F j (x j)).degreeOf j := by
    refine Finset.sum_eq_single j ?_ ?_
    · intro i _ hij
      have hle := degreeOf_eval₂_X_le F i j (lagrangeBasis F (x i))
      simp [Ne.symm hij] at hle
      exact hle
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hdeg_j : (mvLagrangeFactor F j (x j)).degreeOf j < Fintype.card F := by
    have hle := degreeOf_eval₂_X_le F j j (lagrangeBasis F (x j))
    simp only [ite_true] at hle
    have hlt_mem := lagrangeBasis_mem_degreeLT F (x j)
    rw [Polynomial.mem_degreeLT] at hlt_mem
    have hnat : (lagrangeBasis F (x j)).natDegree < Fintype.card F := by
      by_cases hz : lagrangeBasis F (x j) = 0
      · rw [hz, natDegree_zero]; exact Fintype.card_pos
      · rw [degree_eq_natDegree hz] at hlt_mem
        exact_mod_cast hlt_mem
    exact hle.trans_lt hnat
  exact (hprod.trans hsum_eq.le).trans_lt hdeg_j

/-- Explicit multivariate Lagrange interpolant of `φ : (Fin n → F) → F`. -/
noncomputable def mvLagrangeInterp {n : ℕ} (φ : (Fin n → F) → F) : MvPolynomial (Fin n) F :=
  ∑ x : Fin n → F, MvPolynomial.C (φ x) * mvLagrangeBasis F x

theorem mvLagrangeInterp_mem_reduced {n : ℕ} (φ : (Fin n → F) → F) :
    mvLagrangeInterp F φ ∈ mvReducedSubmodule F n := by
  unfold mvLagrangeInterp
  refine Submodule.sum_mem _ ?_
  intro x _
  have hsmul : MvPolynomial.C (φ x) * mvLagrangeBasis F x = φ x • mvLagrangeBasis F x := by
    rw [MvPolynomial.smul_eq_C_mul]
  rw [hsmul]
  exact (mvReducedSubmodule F n).smul_mem (φ x) (mvLagrangeBasis_mem_reduced F x)

theorem mvLagrangeInterp_eval {n : ℕ} (φ : (Fin n → F) → F) (y : Fin n → F) :
    MvPolynomial.eval y (mvLagrangeInterp F φ) = φ y := by
  unfold mvLagrangeInterp
  rw [map_sum, Finset.sum_eq_single y]
  · simp [mvLagrangeBasis_eval_self F y]
  · intro x _ hxy
    simp [mvLagrangeBasis_eval_ne F hxy.symm]
  · intro hnot; exact absurd (Finset.mem_univ y) hnot

/-- Exact `F`-linear isomorphism between reduced multivariate polynomials (every variable
    degree `< q`) and functions `F^n → F`. -/
noncomputable def mvReducedEquiv (n : ℕ) :
    mvReducedSubmodule F n ≃ₗ[F] ((Fin n → F) → F) where
  toFun f x := MvPolynomial.eval x f.1
  map_add' f g := by funext x; simp
  map_smul' c f := by funext x; simp [MvPolynomial.smul_eq_C_mul]
  invFun φ := ⟨mvLagrangeInterp F φ, mvLagrangeInterp_mem_reduced F φ⟩
  left_inv f := by
    ext1
    exact mv_reduced_unique F
      (mvLagrangeInterp_mem_reduced F _)
      f.2
      (fun y => mvLagrangeInterp_eval F _ y)
  right_inv φ := by
    funext y
    exact mvLagrangeInterp_eval F φ y

end MultivariateDimension

section EvaluationCardinality

variable (F : Type*) [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- Domain cardinality: `|F^n| = q^n`. -/
theorem evalDomain_card (n : ℕ) :
    Fintype.card (Fin n → F) = (Fintype.card F) ^ n := by
  simp

/-- Total cardinality of the finite-field evaluation ring `(F^n → F)` is `q ^ (q ^ n)`. -/
theorem evalSpace_card (n : ℕ) :
    Fintype.card ((Fin n → F) → F) = (Fintype.card F) ^ ((Fintype.card F) ^ n) := by
  simp

end EvaluationCardinality

section EvaluationDimension

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- Exact dimension of the evaluation space `F^n → F`: `finrank F (F^n → F) = q^n`. -/
theorem evalSpace_finrank (n : ℕ) :
    Module.finrank F ((Fin n → F) → F) = (Fintype.card F) ^ n := by
  rw [Module.finrank_pi, evalDomain_card F n]

/-- Exact quotient-ring dimension barrier: the reduced multivariate polynomial space
    with `degreeOf i < q` has exact `F`-dimension `q^n`. -/
theorem mvReducedSubmodule_finrank (n : ℕ) :
    Module.finrank F (mvReducedSubmodule F n) = (Fintype.card F) ^ n := by
  rw [(mvReducedEquiv F n).finrank_eq, evalSpace_finrank F n]

end EvaluationDimension

end FrobeniusReduction
