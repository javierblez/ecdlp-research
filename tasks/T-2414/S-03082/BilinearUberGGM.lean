import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Multivariate Schwartz-Zippel Lemma & Generic Bilinear-Group Uber-Assumption in Lean 4

This standalone Lean 4 + Mathlib file formalizes the exact finite Multivariate Schwartz-Zippel
Lemma over prime fields `ZMod r` and applies it to prove the Boneh-Boyen-Goh (2005) / Boyen (2008)
Generic Bilinear-Group Master (Uber) Assumption Theorem together with concrete separations and
lower bounds for ECDLP, CDH, DDH vs Gap-DDH (pairing separation), BDH, and Boneh-Boyen `t`-SDH
(matching Cheon's `O(sqrt(r / t))` barrier):

1. **Univariate Root Bound & Exact Multivariate Schwartz-Zippel Lemma (`ZMod r`, `r` prime)**:
   - `univariate_roots_card_le`: For nonzero `f : Polynomial (ZMod r)`, `|{x | f.eval x = 0}| ≤ f.natDegree`.
   - `schwartz_zippel_card_mul_le`: For ANY `m : ℕ` and nonzero `P : MvPolynomial (Fin m) (ZMod r)`
     with `P.totalDegree ≤ d`: `|{x : Fin m → ZMod r | eval x P = 0}| * r ≤ d * r ^ m`.
   - `schwartz_zippel_prob_le`: Exact rational probability bound `Pr_x[P(x) = 0] ≤ d / r`.

2. **Generic Bilinear-Group Collision & Master (Uber) Assumption Theorems**:
   - `bilinear_collision_union_bound`: For any `M` multivariate polynomials of total degree `≤ d`,
     the accidental-collision probability across all distinct pairs `P_i ≠ P_j` is `≤ C(M, 2) * d / r`.
   - `bilinear_uber_computational_bound`: If a target polynomial `F` (degree `≤ d`) is formally
     distinct from all `M` adversary-generated polynomials `P_i`, then the probability that ANY
     `P_i(x) = F(x)` or any accidental collision occurs is `≤ (C(M, 2) + M) * d / r`.
   - `bilinear_uber_decisional_bound`: For a decisional game distinguishing real target `F(x)`
     from an independent variable `X_rand` (degree `≤ d`), if no formal polynomial identity holds
     among distinct transcripts, distinguishing advantage is `≤ C(M, 2) * d / r`.

3. **Concrete Pairing-Friendly Elliptic-Curve Assumption Barriers & Separations**:
   - `cdh_not_in_linear_span` & `cdh_ggm_barrier`: `X_0 * X_1` has degree 2 and is formally
     outside the degree-1 span `c_0 + c_1 X_0 + c_2 X_1`, proving the `2 * (C(M, 2) + M) / r` CDH bound.
   - `pairing_breaks_ddh_exact`: Explicit bilinear pairing relation `X_0 * X_1 - X_2 = 0` decides
     DDH with probability 1 on pairing-friendly curves (formalizing the Gap-DDH separation).
   - `bdh_not_in_degree_two_span` & `bdh_bilinear_ggm_barrier`: `X_0 * X_1 * X_2` has total degree 3
     and cannot be written as any polynomial of total degree `≤ 2` reachable by a single pairing
     `G_1 × G_1 → G_T`, yielding the `3 * (C(M, 2) + M) / r` BDH lower bound.
   - `qsdh_polynomial_nonidentity` & `qsdh_bilinear_ggm_barrier`: For any `c : ZMod r` and any
     polynomial `R` of degree `≤ 2 * t`, `(X + c) * R ≠ 1` in `(ZMod r)[X]`, proving Boneh-Boyen's
     `(2 * t + 1) * (C(M, 2) + M) / r` `t`-SDH barrier (`Ω(sqrt(r / t))`, matching Cheon's algorithm).
-/

namespace BilinearUberGGM

open Finset BigOperators MvPolynomial

section SchwartzZippel

/-- Univariate polynomial zero-set cardinality over prime field `ZMod r` is at most `f.natDegree`. -/
lemma univariate_roots_card_le {r : ℕ} [Fact (Nat.Prime r)]
    (f : Polynomial (ZMod r)) (hf : f ≠ 0) :
    (Finset.univ.filter (fun x : ZMod r => Polynomial.eval x f = 0)).card ≤ f.natDegree := by
  have hsub : Finset.univ.filter (fun x : ZMod r => Polynomial.eval x f = 0) ⊆ f.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot.def]
    exact (Finset.mem_filter.mp hx).2
  calc
    (Finset.univ.filter (fun x : ZMod r => Polynomial.eval x f = 0)).card
      ≤ f.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ f.roots.card := Multiset.toFinset_card_le f.roots
    _ ≤ f.natDegree := Polynomial.card_roots' f

/-- Total-degree invariant for polynomials in `Polynomial (MvPolynomial (Fin m) (ZMod r))`:
every nonzero coefficient `Q.coeff k` has `totalDegree + k ≤ d`. -/
def PolyTotalDegLe {r m : ℕ} (d : ℕ) (Q : Polynomial (MvPolynomial (Fin m) (ZMod r))) : Prop :=
  ∀ k : ℕ, Q.coeff k ≠ 0 → (Q.coeff k).totalDegree + k ≤ d

lemma polyTotalDegLe_mono {r m d₁ d₂ : ℕ} {Q : Polynomial (MvPolynomial (Fin m) (ZMod r))}
    (h : PolyTotalDegLe d₁ Q) (hle : d₁ ≤ d₂) : PolyTotalDegLe d₂ Q :=
  fun k hk => le_trans (h k hk) hle

lemma polyTotalDegLe_zero {r m d : ℕ} :
    PolyTotalDegLe (r := r) (m := m) d 0 := by
  intro k hk; simp at hk

lemma polyTotalDegLe_add {r m d : ℕ} {A B : Polynomial (MvPolynomial (Fin m) (ZMod r))}
    (hA : PolyTotalDegLe d A) (hB : PolyTotalDegLe d B) : PolyTotalDegLe d (A + B) := by
  intro k hk
  rw [Polynomial.coeff_add] at hk ⊢
  by_cases ha : A.coeff k = 0
  · rw [ha, zero_add] at hk ⊢
    exact hB k hk
  · by_cases hb : B.coeff k = 0
    · rw [hb, add_zero] at hk ⊢
      exact hA k hk
    · have h1 := MvPolynomial.totalDegree_add (A.coeff k) (B.coeff k)
      have ha' := hA k ha
      have hb' := hB k hb
      omega

lemma polyTotalDegLe_sum {r m d : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → Polynomial (MvPolynomial (Fin m) (ZMod r)))
    (hf : ∀ i ∈ S, PolyTotalDegLe d (f i)) :
    PolyTotalDegLe d (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [polyTotalDegLe_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact polyTotalDegLe_add (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma totalDegree_finset_sum_le {σ R ι : Type*} [CommSemiring R] (S : Finset ι)
    (f : ι → MvPolynomial σ R) (d : ℕ) (hf : ∀ i ∈ S, (f i).totalDegree ≤ d) :
    (∑ i ∈ S, f i).totalDegree ≤ d := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (hf a (Finset.mem_insert_self a s)) (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

lemma polyTotalDegLe_mul {r m d₁ d₂ : ℕ} {A B : Polynomial (MvPolynomial (Fin m) (ZMod r))}
    (hA : PolyTotalDegLe d₁ A) (hB : PolyTotalDegLe d₂ B) :
    PolyTotalDegLe (d₁ + d₂) (A * B) := by
  intro k hk
  rw [Polynomial.coeff_mul] at hk ⊢
  have hne : ∃ ij ∈ Finset.antidiagonal k, A.coeff ij.1 * B.coeff ij.2 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hk (Finset.sum_eq_zero hall)
  obtain ⟨ij0, hij0, hnz0⟩ := hne
  have ha0 : A.coeff ij0.1 ≠ 0 := left_ne_zero_of_mul hnz0
  have hb0 : B.coeff ij0.2 ≠ 0 := right_ne_zero_of_mul hnz0
  have hsum0 : ij0.1 + ij0.2 = k := Finset.mem_antidiagonal.mp hij0
  have hk_le : k ≤ d₁ + d₂ := by
    have := hA ij0.1 ha0
    have := hB ij0.2 hb0
    omega
  have hsum_deg : (∑ ij ∈ Finset.antidiagonal k, A.coeff ij.1 * B.coeff ij.2).totalDegree ≤
      d₁ + d₂ - k := by
    apply totalDegree_finset_sum_le
    intro ij hij
    by_cases h0 : A.coeff ij.1 * B.coeff ij.2 = 0
    · rw [h0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
    · have ha : A.coeff ij.1 ≠ 0 := left_ne_zero_of_mul h0
      have hb : B.coeff ij.2 ≠ 0 := right_ne_zero_of_mul h0
      have hadd : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
      have hmul := MvPolynomial.totalDegree_mul (A.coeff ij.1) (B.coeff ij.2)
      have ha' := hA ij.1 ha
      have hb' := hB ij.2 hb
      omega
  omega

lemma polyTotalDegLe_pow {r m d : ℕ} {A : Polynomial (MvPolynomial (Fin m) (ZMod r))}
    (hA : PolyTotalDegLe d A) : ∀ n : ℕ, PolyTotalDegLe (n * d) (A ^ n)
  | 0 => by
      intro k hk
      rw [pow_zero, Polynomial.coeff_one] at hk ⊢
      split_ifs at hk with h0
      · subst h0; simp
      · exact False.elim (hk rfl)
  | n + 1 => by
      rw [pow_succ, Nat.succ_mul]
      exact polyTotalDegLe_mul (polyTotalDegLe_pow hA n) hA

lemma polyTotalDegLe_finSuccEquiv_X {r m : ℕ} (i : Fin (m + 1)) :
    PolyTotalDegLe (r := r) (m := m) 1 (MvPolynomial.finSuccEquiv (ZMod r) m (MvPolynomial.X i)) := by
  cases i using Fin.cases with
  | zero =>
      rw [MvPolynomial.finSuccEquiv_X_zero]
      intro k hk
      rw [Polynomial.coeff_X] at hk ⊢
      split_ifs at hk with h1
      · subst h1; simp
      · exact False.elim (hk rfl)
  | succ j =>
      rw [MvPolynomial.finSuccEquiv_X_succ]
      intro k hk
      rw [Polynomial.coeff_C] at hk ⊢
      split_ifs at hk with h0
      · subst h0
        simp only [add_zero]
        change (MvPolynomial.monomial (Finsupp.single j 1) (1 : ZMod r)).totalDegree ≤ 1
        exact le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.single j 1) (1 : ZMod r)) (by simp)
      · exact False.elim (hk rfl)

lemma polyTotalDegLe_finSuccEquiv_monomial {r m : ℕ} (e : Fin (m + 1) →₀ ℕ) (a : ZMod r) :
    PolyTotalDegLe (r := r) (m := m) (e.sum fun _ n => n)
      (MvPolynomial.finSuccEquiv (ZMod r) m (MvPolynomial.monomial e a)) := by
  rw [MvPolynomial.monomial_eq, map_mul]
  have hC_eq : MvPolynomial.finSuccEquiv (ZMod r) m (MvPolynomial.C a) =
      Polynomial.C (MvPolynomial.C a) := by
    change (MvPolynomial.finSuccEquiv (ZMod r) m) (algebraMap (ZMod r) _ a) =
      algebraMap (ZMod r) (Polynomial (MvPolynomial (Fin m) (ZMod r))) a
    exact (MvPolynomial.finSuccEquiv (ZMod r) m).commutes a
  rw [hC_eq]
  have hC : PolyTotalDegLe (r := r) (m := m) 0 (Polynomial.C (MvPolynomial.C a)) := by
    intro k hk
    rw [Polynomial.coeff_C] at hk ⊢
    split_ifs at hk with h0
    · subst h0; simp
    · exact False.elim (hk rfl)
  have hprod : ∀ (S : Finset (Fin (m + 1))),
      PolyTotalDegLe (r := r) (m := m) (∑ i ∈ S, e i)
        (MvPolynomial.finSuccEquiv (ZMod r) m (∏ i ∈ S, MvPolynomial.X i ^ e i)) := by
    intro S
    classical
    induction S using Finset.induction with
    | empty =>
        simp only [Finset.sum_empty, Finset.prod_empty, map_one]
        intro k hk
        rw [Polynomial.coeff_one] at hk ⊢
        split_ifs at hk with h0
        · subst h0; simp
        · exact False.elim (hk rfl)
    | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.prod_insert hi, map_mul, map_pow]
        have hpow : PolyTotalDegLe (r := r) (m := m) (e i)
            ((MvPolynomial.finSuccEquiv (ZMod r) m (MvPolynomial.X i)) ^ e i) := by
          simpa [mul_one] using polyTotalDegLe_pow (polyTotalDegLe_finSuccEquiv_X (r := r) (m := m) i) (e i)
        exact polyTotalDegLe_mul hpow ih
  have hmul := polyTotalDegLe_mul hC (hprod e.support)
  simpa [Finsupp.prod, Finsupp.sum, zero_add] using hmul

/-- Key degree preservation lemma for `finSuccEquiv`:
every nonzero coefficient `k` of `finSuccEquiv P` has `totalDegree + k ≤ P.totalDegree`. -/
lemma finSuccEquiv_polyTotalDegLe {r m : ℕ}
    (P : MvPolynomial (Fin (m + 1)) (ZMod r)) :
    PolyTotalDegLe P.totalDegree (MvPolynomial.finSuccEquiv (ZMod r) m P) := by
  have has := P.as_sum
  have haux : ∀ (S : Finset (Fin (m + 1) →₀ ℕ)) (c : (Fin (m + 1) →₀ ℕ) → ZMod r) (d : ℕ),
      (∀ e ∈ S, (e.sum fun _ n => n) ≤ d) →
      PolyTotalDegLe d (MvPolynomial.finSuccEquiv (ZMod r) m (∑ e ∈ S, MvPolynomial.monomial e (c e))) := by
    intro S c d hle
    rw [map_sum]
    apply polyTotalDegLe_sum S
    intro e he
    exact polyTotalDegLe_mono (polyTotalDegLe_finSuccEquiv_monomial e (c e)) (hle e he)
  conv_rhs => rw [has]
  exact haux P.support _ P.totalDegree (fun e he => MvPolynomial.le_totalDegree he)

lemma finSuccEquiv_natDegree_le_totalDegree {r m : ℕ} [Fact (Nat.Prime r)]
    (P : MvPolynomial (Fin (m + 1)) (ZMod r)) :
    (MvPolynomial.finSuccEquiv (ZMod r) m P).natDegree ≤ P.totalDegree := by
  by_cases hP : P = 0
  · subst hP; simp
  · have hQ : MvPolynomial.finSuccEquiv (ZMod r) m P ≠ 0 :=
      (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv (ZMod r) m).injective).mpr hP
    have hlc : (MvPolynomial.finSuccEquiv (ZMod r) m P).coeff
        (MvPolynomial.finSuccEquiv (ZMod r) m P).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hQ
    have h := finSuccEquiv_polyTotalDegLe P _ hlc
    omega

/-- Explicit equivalence `ZMod r × (Fin m → ZMod r) ≃ (Fin (m + 1) → ZMod r)` via `Fin.cons`. -/
def consEquiv (r m : ℕ) : (ZMod r × (Fin m → ZMod r)) ≃ (Fin (m + 1) → ZMod r) where
  toFun u := Fin.cons u.1 u.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv u := by
    ext
    · simp
    · simp
  right_inv x := by
    funext i
    cases i using Fin.cases <;> simp

/-- **Theorem 1 (Exact Multivariate Schwartz-Zippel Cardinality Bound over `ZMod r`)**:
For ANY `m : ℕ`, prime `r`, nonzero `P : MvPolynomial (Fin m) (ZMod r)`, and `d ≥ P.totalDegree`:
  `|{x : Fin m → ZMod r | MvPolynomial.eval x P = 0}| * r ≤ d * r ^ m`. -/
theorem schwartz_zippel_card_mul_le {r : ℕ} [Fact (Nat.Prime r)] :
    ∀ (m : ℕ) (P : MvPolynomial (Fin m) (ZMod r)) (d : ℕ),
      P ≠ 0 → P.totalDegree ≤ d →
      (Finset.univ.filter (fun x : Fin m → ZMod r => MvPolynomial.eval x P = 0)).card * r ≤
        d * r ^ m
  | 0, P, d, hP, _ => by
      have hzero : Finset.univ.filter (fun x : Fin 0 → ZMod r => MvPolynomial.eval x P = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro heval
        apply hP
        let e0 := MvPolynomial.isEmptyAlgEquiv (ZMod r) (Fin 0)
        have hPeq : P = MvPolynomial.C (e0 P) := by
          have := e0.symm_apply_apply P
          simpa [e0] using this.symm
        rw [hPeq, MvPolynomial.eval_C] at heval
        rw [hPeq, heval, map_zero]
      rw [hzero, Finset.card_empty, zero_mul]
      exact Nat.zero_le _
  | m + 1, P, d, hP, hdeg => by
      let Q := MvPolynomial.finSuccEquiv (ZMod r) m P
      have hQ_ne : Q ≠ 0 :=
        (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv (ZMod r) m).injective).mpr hP
      let k := Q.natDegree
      let L : MvPolynomial (Fin m) (ZMod r) := Q.leadingCoeff
      have hL_ne : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
      have hLk : L.totalDegree + k ≤ P.totalDegree :=
        finSuccEquiv_polyTotalDegLe P k hL_ne
      have hk_le_d : k ≤ d := le_trans (finSuccEquiv_natDegree_le_totalDegree P) hdeg
      have hL_deg : L.totalDegree ≤ d - k := by omega
      let e := consEquiv r m
      have hcard_eq :
          (Finset.univ.filter (fun x : Fin (m + 1) → ZMod r => MvPolynomial.eval x P = 0)).card =
          (Finset.univ.filter (fun u : ZMod r × (Fin m → ZMod r) =>
            MvPolynomial.eval (Fin.cons u.1 u.2) P = 0)).card := by
        refine Finset.card_bij (fun x _ => e.symm x) (fun x hx => ?_) (fun _ _ _ _ h => e.symm.injective h)
          (fun u hu => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          have hcons : Fin.cons (e.symm x).1 (e.symm x).2 = x := e.apply_symm_apply x
          rwa [hcons]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact ⟨e u, hu, e.symm_apply_apply u⟩
      rw [hcard_eq]
      let Z := Finset.univ.filter (fun u : ZMod r × (Fin m → ZMod r) =>
        MvPolynomial.eval (Fin.cons u.1 u.2) P = 0)
      let Z_bad := Z.filter (fun u => MvPolynomial.eval u.2 L = 0)
      let Z_good := Z.filter (fun u => MvPolynomial.eval u.2 L ≠ 0)
      have hsplit : Z.card ≤ Z_bad.card + Z_good.card := by
        have hsub : Z ⊆ Z_bad ∪ Z_good := by
          intro u hu
          by_cases hl : MvPolynomial.eval u.2 L = 0
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hl⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hbad : Z_bad.card ≤
          r * (Finset.univ.filter (fun x' : Fin m → ZMod r => MvPolynomial.eval x' L = 0)).card := by
        have hsub : Z_bad ⊆ (Finset.univ : Finset (ZMod r)) ×ˢ
            (Finset.univ.filter (fun x' : Fin m → ZMod r => MvPolynomial.eval x' L = 0)) := by
          intro u hu
          rw [Finset.mem_product]
          exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩⟩
        calc
          Z_bad.card ≤ ((Finset.univ : Finset (ZMod r)) ×ˢ
              (Finset.univ.filter (fun x' : Fin m → ZMod r => MvPolynomial.eval x' L = 0))).card :=
            Finset.card_le_card hsub
          _ = r * (Finset.univ.filter (fun x' : Fin m → ZMod r => MvPolynomial.eval x' L = 0)).card := by
            rw [Finset.card_product, Finset.card_univ, ZMod.card r]
      have hih := schwartz_zippel_card_mul_le m L (d - k) hL_ne hL_deg
      have hbad_mul : Z_bad.card * r ≤ (d - k) * r ^ (m + 1) := by
        calc
          Z_bad.card * r
            ≤ (r * (Finset.univ.filter (fun x' : Fin m → ZMod r => MvPolynomial.eval x' L = 0)).card) * r :=
              Nat.mul_le_mul_right r hbad
          _ = r * ((Finset.univ.filter (fun x' : Fin m → ZMod r => MvPolynomial.eval x' L = 0)).card * r) := by
              ring
          _ ≤ r * ((d - k) * r ^ m) := Nat.mul_le_mul_left r hih
          _ = (d - k) * r ^ (m + 1) := by rw [pow_succ]; ring
      have hgood : Z_good.card ≤ k * r ^ m := by
        have hfiber : Z_good.card =
            ∑ x' ∈ (Finset.univ : Finset (Fin m → ZMod r)), (Z_good.filter (fun u => u.2 = x')).card :=
          Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (fun _ _ => Finset.mem_univ _)
        rw [hfiber]
        have hterm : ∀ x' : Fin m → ZMod r, (Z_good.filter (fun u => u.2 = x')).card ≤ k := by
          intro x'
          by_cases hl : MvPolynomial.eval x' L = 0
          · have hemp : Z_good.filter (fun u => u.2 = x') = ∅ := by
              ext u
              simp only [Z_good, Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨⟨_, hne⟩, rfl⟩
              exact hne hl
            rw [hemp, Finset.card_empty]
            exact Nat.zero_le _
          · let fx : Polynomial (ZMod r) := Q.map (MvPolynomial.eval x')
            have hfx_coeff_k : fx.coeff k = MvPolynomial.eval x' L := by
              change (Q.map (MvPolynomial.eval x')).coeff k = MvPolynomial.eval x' (Q.coeff k)
              exact Polynomial.coeff_map (MvPolynomial.eval x') k
            have hfx_ne : fx ≠ 0 := by
              intro h0
              have : fx.coeff k = 0 := by rw [h0]; simp
              rw [hfx_coeff_k] at this
              exact hl this
            have hfx_deg : fx.natDegree ≤ k := Polynomial.natDegree_map_le
            have hcard_le : (Z_good.filter (fun u => u.2 = x')).card ≤
                (Finset.univ.filter (fun x0 : ZMod r => Polynomial.eval x0 fx = 0)).card := by
              refine Finset.card_le_card_of_injOn Prod.fst (fun u hu => ?_) (fun a ha b hb hfst => ?_)
              · simp only [Finset.mem_coe, Z_good, Z, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
                rcases hu with ⟨⟨hevalP, _⟩, hu2⟩
                rw [hu2] at hevalP
                have hrel := MvPolynomial.eval_eq_eval_mv_eval' x' u.1 P
                change Polynomial.eval u.1 (Q.map (MvPolynomial.eval x')) = 0
                rw [← hrel]
                exact hevalP
              · simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
                exact Prod.ext hfst (ha.2.trans hb.2.symm)
            exact le_trans hcard_le (le_trans (univariate_roots_card_le fx hfx_ne) hfx_deg)
        calc
          ∑ x' ∈ (Finset.univ : Finset (Fin m → ZMod r)), (Z_good.filter (fun u => u.2 = x')).card
            ≤ ∑ _x' : Fin m → ZMod r, k := Finset.sum_le_sum (fun x' _ => hterm x')
          _ = (Fintype.card (Fin m → ZMod r)) * k := by simp [Finset.sum_const]
          _ = k * r ^ m := by simp [ZMod.card, mul_comm]
      have hgood_mul : Z_good.card * r ≤ k * r ^ (m + 1) := by
        calc
          Z_good.card * r ≤ (k * r ^ m) * r := Nat.mul_le_mul_right r hgood
          _ = k * r ^ (m + 1) := by rw [pow_succ]; ring
      calc
        Z.card * r ≤ (Z_bad.card + Z_good.card) * r := Nat.mul_le_mul_right r hsplit
        _ = Z_bad.card * r + Z_good.card * r := add_mul _ _ _
        _ ≤ (d - k) * r ^ (m + 1) + k * r ^ (m + 1) := Nat.add_le_add hbad_mul hgood_mul
        _ = ((d - k) + k) * r ^ (m + 1) := (add_mul _ _ _).symm
        _ = d * r ^ (m + 1) := by rw [Nat.sub_add_cancel hk_le_d]

/-- **Theorem 2 (Multivariate Schwartz-Zippel Probability Bound in `ℚ`)**:
For ANY `m : ℕ`, prime `r`, nonzero `P : MvPolynomial (Fin m) (ZMod r)` of `totalDegree ≤ d`:
  `Pr_x[eval x P = 0] ≤ d / r`. -/
theorem schwartz_zippel_prob_le {r m : ℕ} [Fact (Nat.Prime r)]
    (P : MvPolynomial (Fin m) (ZMod r)) (d : ℕ) (hP : P ≠ 0) (hdeg : P.totalDegree ≤ d) :
    ((Finset.univ.filter (fun x : Fin m → ZMod r => MvPolynomial.eval x P = 0)).card : ℚ) /
      ((r : ℚ) ^ m) ≤ (d : ℚ) / (r : ℚ) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  have hrm_pos : (0 : ℚ) < (r : ℚ) ^ m := pow_pos hr_pos m
  have hnat : ((Finset.univ.filter (fun x : Fin m → ZMod r => MvPolynomial.eval x P = 0)).card : ℚ) * (r : ℚ) ≤
      (d : ℚ) * (r : ℚ) ^ m := by
    exact_mod_cast schwartz_zippel_card_mul_le m P d hP hdeg
  rw [div_le_div_iff₀ hrm_pos hr_pos]
  exact hnat

end SchwartzZippel

section BilinearUberAssumption

/-- Strict index pairs `(i, j)` with `i < j` in `Fin M`. -/
def strictPairs (M : ℕ) : Finset (Fin M × Fin M) :=
  Finset.univ.filter (fun ij : Fin M × Fin M => ij.1 < ij.2)

lemma card_strictPairs (M : ℕ) : (strictPairs M).card = Nat.choose M 2 := by
  induction M with
  | zero => simp [strictPairs]
  | succ n ih =>
    have hsplit : (strictPairs (n + 1)).card = (strictPairs n).card + n := by
      let S_old := (strictPairs (n + 1)).filter (fun ij => ij.2.val < n)
      let S_new := (strictPairs (n + 1)).filter (fun ij => ¬ (ij.2.val < n))
      have hdisj : Disjoint S_old S_new := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
      have hunion : S_old ∪ S_new = strictPairs (n + 1) := by
        ext x; simp only [S_old, S_new, Finset.mem_union, Finset.mem_filter]; tauto
      have hpart : (strictPairs (n + 1)).card = S_old.card + S_new.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hold : S_old.card = (strictPairs n).card := by
        refine Finset.card_bij
          (fun ij hij => (⟨ij.1.val, by
            simp only [S_old, strictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij
            have : ij.1.val < ij.2.val := hij.1; omega⟩,
           ⟨ij.2.val, by
            simp only [S_old, strictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij
            exact hij.2⟩))
          (fun ij hij => ?_)
          (fun a ha b hb heq => ?_)
          (fun uv huv => ?_)
        · simp only [S_old, strictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢; exact hij.1
        · simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
          exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
        · simp only [strictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at huv
          refine ⟨(⟨uv.1.val, Nat.lt_succ_of_lt uv.1.isLt⟩, ⟨uv.2.val, Nat.lt_succ_of_lt uv.2.isLt⟩), ?_, rfl⟩
          simp only [S_old, strictPairs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨huv, uv.2.isLt⟩
      have hnew : S_new.card = n := by
        have hbij : S_new.card = (Finset.range n).card := by
          refine Finset.card_bij (fun ij _ => ij.1.val) (fun ij hij => ?_) (fun a ha b hb heq => ?_) (fun k hk => ?_)
          · simp only [S_new, strictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij
            have h1 : ij.1.val < ij.2.val := hij.1
            have h2 : ij.2.val = n := by omega
            rw [Finset.mem_range]
            omega
          · simp only [S_new, strictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            have ha2 : a.2.val = n := by omega
            have hb2 : b.2.val = n := by omega
            exact Prod.ext (Fin.ext heq) (Fin.ext (ha2.trans hb2.symm))
          · rw [Finset.mem_range] at hk
            refine ⟨(⟨k, Nat.lt_succ_of_lt hk⟩, ⟨n, Nat.lt_succ_self n⟩), ?_, rfl⟩
            simp only [S_new, strictPairs, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hk, by omega⟩
        simpa using hbij
      omega
    rw [hsplit, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Accidental collision event: two formally distinct polynomials `P i ≠ P j` collide at `x`. -/
def accidentalCollision {r m M : ℕ} (P : Fin M → MvPolynomial (Fin m) (ZMod r))
    (x : Fin m → ZMod r) : Prop :=
  ∃ i j : Fin M, i < j ∧ P i ≠ P j ∧ MvPolynomial.eval x (P i) = MvPolynomial.eval x (P j)

instance {r m M : ℕ} (P : Fin M → MvPolynomial (Fin m) (ZMod r)) (x : Fin m → ZMod r) :
    Decidable (accidentalCollision P x) := by
  unfold accidentalCollision
  infer_instance

/-- **Theorem 3 (Generic Bilinear-Group Accidental-Collision Union Bound)**:
For ANY family `P : Fin M → MvPolynomial (Fin m) (ZMod r)` of polynomials of total degree `≤ d`:
  `Pr_x[∃ i < j, P i ≠ P j ∧ P i (x) = P j (x)] ≤ Nat.choose M 2 * d / r`. -/
theorem bilinear_collision_union_bound {r m M d : ℕ} [Fact (Nat.Prime r)]
    (P : Fin M → MvPolynomial (Fin m) (ZMod r))
    (hdeg : ∀ i : Fin M, (P i).totalDegree ≤ d) :
    ((Finset.univ.filter (fun x : Fin m → ZMod r => accidentalCollision P x)).card : ℚ) /
      ((r : ℚ) ^ m) ≤ ((Nat.choose M 2 : ℕ) : ℚ) * (d : ℚ) / (r : ℚ) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  have hrm_pos : (0 : ℚ) < (r : ℚ) ^ m := pow_pos hr_pos m
  let Pairs := (strictPairs M).filter (fun ij => P ij.1 ≠ P ij.2)
  have hsub : Finset.univ.filter (fun x : Fin m → ZMod r => accidentalCollision P x) ⊆
      Pairs.biUnion (fun ij => Finset.univ.filter (fun x : Fin m → ZMod r =>
        MvPolynomial.eval x (P ij.1 - P ij.2) = 0)) := by
    intro x hx
    obtain ⟨i, j, hij, hne, hev⟩ := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_biUnion]
    refine ⟨(i, j), ?_, ?_⟩
    · simp only [Pairs, strictPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hij, hne⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_sub, sub_eq_zero]
      exact hev
  have hcard :
      ((Finset.univ.filter (fun x : Fin m → ZMod r => accidentalCollision P x)).card : ℚ) / ((r : ℚ) ^ m) ≤
      ∑ ij ∈ Pairs, ((Finset.univ.filter (fun x : Fin m → ZMod r =>
        MvPolynomial.eval x (P ij.1 - P ij.2) = 0)).card : ℚ) / ((r : ℚ) ^ m) := by
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hrm_pos)
    have hnat : (Finset.univ.filter (fun x : Fin m → ZMod r => accidentalCollision P x)).card ≤
        ∑ ij ∈ Pairs, (Finset.univ.filter (fun x : Fin m → ZMod r =>
          MvPolynomial.eval x (P ij.1 - P ij.2) = 0)).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    exact_mod_cast hnat
  have hterm : ∀ ij ∈ Pairs,
      ((Finset.univ.filter (fun x : Fin m → ZMod r =>
        MvPolynomial.eval x (P ij.1 - P ij.2) = 0)).card : ℚ) / ((r : ℚ) ^ m) ≤ (d : ℚ) / (r : ℚ) := by
    intro ij hij
    have hne : P ij.1 - P ij.2 ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hij).2
    have hd : (P ij.1 - P ij.2).totalDegree ≤ d := by
      have h1 := MvPolynomial.totalDegree_sub (P ij.1) (P ij.2)
      exact le_trans h1 (max_le (hdeg ij.1) (hdeg ij.2))
    exact schwartz_zippel_prob_le (P ij.1 - P ij.2) d hne hd
  calc
    ((Finset.univ.filter (fun x : Fin m → ZMod r => accidentalCollision P x)).card : ℚ) / ((r : ℚ) ^ m)
      ≤ ∑ ij ∈ Pairs, ((Finset.univ.filter (fun x : Fin m → ZMod r =>
          MvPolynomial.eval x (P ij.1 - P ij.2) = 0)).card : ℚ) / ((r : ℚ) ^ m) := hcard
    _ ≤ ∑ _ij ∈ Pairs, ((d : ℚ) / (r : ℚ)) := Finset.sum_le_sum hterm
    _ = (Pairs.card : ℚ) * ((d : ℚ) / (r : ℚ)) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.choose M 2 : ℕ) : ℚ) * ((d : ℚ) / (r : ℚ)) := by
        have hcle : Pairs.card ≤ Nat.choose M 2 := by
          rw [← card_strictPairs M]
          exact Finset.card_le_card (Finset.filter_subset _ _)
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcle) (div_nonneg (Nat.cast_nonneg d) (le_of_lt hr_pos))
    _ = ((Nat.choose M 2 : ℕ) : ℚ) * (d : ℚ) / (r : ℚ) := by ring

/-- Target-hit event: some adversary polynomial `P i` agrees with target `F` at `x`. -/
def targetHit {r m M : ℕ} (P : Fin M → MvPolynomial (Fin m) (ZMod r))
    (F : MvPolynomial (Fin m) (ZMod r)) (x : Fin m → ZMod r) : Prop :=
  ∃ i : Fin M, MvPolynomial.eval x (P i) = MvPolynomial.eval x F

instance {r m M : ℕ} (P : Fin M → MvPolynomial (Fin m) (ZMod r))
    (F : MvPolynomial (Fin m) (ZMod r)) (x : Fin m → ZMod r) :
    Decidable (targetHit P F x) := by
  unfold targetHit
  infer_instance

/-- **Theorem 4 (Boneh-Boyen-Goh / Boyen Master Computational Uber-Assumption Theorem)**:
Let `P : Fin M → MvPolynomial (Fin m) (ZMod r)` be the `M` formal polynomials produced by a
generic bilinear-group adversary (each of `totalDegree ≤ d`) and `F` a target polynomial of
`totalDegree ≤ d` formally distinct from every `P i` (`∀ i, P i ≠ F`). Then the probability over
uniform secret `x : Fin m → ZMod r` that EITHER `P` suffers an accidental collision OR ANY `P i`
equals the target `F(x)` is at most `(C(M, 2) + M) * d / r`. -/
theorem bilinear_uber_computational_bound {r m M d : ℕ} [Fact (Nat.Prime r)]
    (P : Fin M → MvPolynomial (Fin m) (ZMod r))
    (F : MvPolynomial (Fin m) (ZMod r))
    (hdegP : ∀ i : Fin M, (P i).totalDegree ≤ d)
    (hdegF : F.totalDegree ≤ d)
    (hindep : ∀ i : Fin M, P i ≠ F) :
    ((Finset.univ.filter (fun x : Fin m → ZMod r =>
      accidentalCollision P x ∨ targetHit P F x)).card : ℚ) / ((r : ℚ) ^ m) ≤
      (((Nat.choose M 2 + M : ℕ) : ℚ) * (d : ℚ)) / (r : ℚ) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  have hrm_pos : (0 : ℚ) < (r : ℚ) ^ m := pow_pos hr_pos m
  have hunion :
      (Finset.univ.filter (fun x : Fin m → ZMod r => accidentalCollision P x ∨ targetHit P F x)).card ≤
      (Finset.univ.filter (fun x : Fin m → ZMod r => accidentalCollision P x)).card +
      (Finset.univ.filter (fun x : Fin m → ZMod r => targetHit P F x)).card := by
    have hsub : Finset.univ.filter (fun x : Fin m → ZMod r => accidentalCollision P x ∨ targetHit P F x) ⊆
        Finset.univ.filter (fun x : Fin m → ZMod r => accidentalCollision P x) ∪
        Finset.univ.filter (fun x : Fin m → ZMod r => targetHit P F x) := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hhit :
      ((Finset.univ.filter (fun x : Fin m → ZMod r => targetHit P F x)).card : ℚ) / ((r : ℚ) ^ m) ≤
      (M : ℚ) * (d : ℚ) / (r : ℚ) := by
    have hsub : Finset.univ.filter (fun x : Fin m → ZMod r => targetHit P F x) ⊆
        (Finset.univ : Finset (Fin M)).biUnion (fun i =>
          Finset.univ.filter (fun x : Fin m → ZMod r => MvPolynomial.eval x (P i - F) = 0)) := by
      intro x hx
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_univ i, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_sub, sub_eq_zero]
      exact hi
    have hsum :
        ((Finset.univ.filter (fun x : Fin m → ZMod r => targetHit P F x)).card : ℚ) / ((r : ℚ) ^ m) ≤
        ∑ i : Fin M, ((Finset.univ.filter (fun x : Fin m → ZMod r =>
          MvPolynomial.eval x (P i - F) = 0)).card : ℚ) / ((r : ℚ) ^ m) := by
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (le_of_lt hrm_pos)
      exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    calc
      ((Finset.univ.filter (fun x : Fin m → ZMod r => targetHit P F x)).card : ℚ) / ((r : ℚ) ^ m)
        ≤ ∑ i : Fin M, ((Finset.univ.filter (fun x : Fin m → ZMod r =>
            MvPolynomial.eval x (P i - F) = 0)).card : ℚ) / ((r : ℚ) ^ m) := hsum
      _ ≤ ∑ _i : Fin M, ((d : ℚ) / (r : ℚ)) := Finset.sum_le_sum (fun i _ =>
            schwartz_zippel_prob_le (P i - F) d (sub_ne_zero.mpr (hindep i))
              (le_trans (MvPolynomial.totalDegree_sub (P i) F) (max_le (hdegP i) hdegF)))
      _ = (M : ℚ) * (d : ℚ) / (r : ℚ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  have hcoll := bilinear_collision_union_bound P hdegP
  have hdiv :
      ((Finset.univ.filter (fun x : Fin m → ZMod r => accidentalCollision P x ∨ targetHit P F x)).card : ℚ) /
        ((r : ℚ) ^ m) ≤
      ((Finset.univ.filter (fun x : Fin m → ZMod r => accidentalCollision P x)).card : ℚ) / ((r : ℚ) ^ m) +
      ((Finset.univ.filter (fun x : Fin m → ZMod r => targetHit P F x)).card : ℚ) / ((r : ℚ) ^ m) := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hrm_pos)
    exact_mod_cast hunion
  have hcomb : ((Nat.choose M 2 : ℕ) : ℚ) * (d : ℚ) / (r : ℚ) + (M : ℚ) * (d : ℚ) / (r : ℚ) =
      (((Nat.choose M 2 + M : ℕ) : ℚ) * (d : ℚ)) / (r : ℚ) := by
    push_cast
    ring
  linarith

/-- **Theorem 5 (Master Decisional Uber-Assumption Advantage Bound)**:
Suppose an adversary in two worlds (Real `P_real` with target `F(x)`, Ideal `P_ideal` with fresh
variable `X_rand`) outputs bit `b : (Fin M → Fin M → Bool) → Bool` depending only on the
collision matrix. If `P_real` and `P_ideal` induce identical formal equality patterns
(`∀ i j, P_real i = P_real j ↔ P_ideal i = P_ideal j`), then outside the accidental-collision sets
both worlds produce the exact same constant bit, so the distinguishing advantage satisfies
`|Pr[b(real)=1] - Pr[b(ideal)=1]| ≤ C(M, 2) * d / r`. -/
theorem bilinear_uber_decisional_bound {r m M d : ℕ} [Fact (Nat.Prime r)]
    (P_real P_ideal : Fin M → MvPolynomial (Fin m) (ZMod r))
    (hdegR : ∀ i : Fin M, (P_real i).totalDegree ≤ d)
    (hdegI : ∀ i : Fin M, (P_ideal i).totalDegree ≤ d)
    (hformal : ∀ i j : Fin M, P_real i = P_real j ↔ P_ideal i = P_ideal j)
    (dec : (Fin M → Fin M → Bool) → Bool) :
    let matR := fun (x : Fin m → ZMod r) (i j : Fin M) =>
      decide (MvPolynomial.eval x (P_real i) = MvPolynomial.eval x (P_real j))
    let matI := fun (x : Fin m → ZMod r) (i j : Fin M) =>
      decide (MvPolynomial.eval x (P_ideal i) = MvPolynomial.eval x (P_ideal j))
    let pR : ℚ := ((Finset.univ.filter (fun x => dec (matR x) = true)).card : ℚ) / ((r : ℚ) ^ m)
    let pI : ℚ := ((Finset.univ.filter (fun x => dec (matI x) = true)).card : ℚ) / ((r : ℚ) ^ m)
    |pR - pI| ≤ ((Nat.choose M 2 : ℕ) : ℚ) * (d : ℚ) / (r : ℚ) := by
  intro matR matI pR pI
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  have hrm_pos : (0 : ℚ) < (r : ℚ) ^ m := pow_pos hr_pos m
  let mat0 : Fin M → Fin M → Bool := fun i j => decide (P_real i = P_real j)
  have hR_good : ∀ x : Fin m → ZMod r, ¬ accidentalCollision P_real x → matR x = mat0 := by
    intro x hno
    funext i j
    simp only [matR, mat0, decide_eq_decide]
    constructor
    · intro hev
      by_contra hne
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hno ⟨i, j, hij, hne, hev⟩
      · exact hne rfl
      · exact hno ⟨j, i, hji, Ne.symm hne, hev.symm⟩
    · intro heq; rw [heq]
  have hI_good : ∀ x : Fin m → ZMod r, ¬ accidentalCollision P_ideal x → matI x = mat0 := by
    intro x hno
    funext i j
    simp only [matI, mat0, decide_eq_decide]
    rw [hformal i j]
    constructor
    · intro hev
      by_contra hne
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hno ⟨i, j, hij, hne, hev⟩
      · exact hne rfl
      · exact hno ⟨j, i, hji, Ne.symm hne, hev.symm⟩
    · intro heq; rw [heq]
  have hbR := bilinear_collision_union_bound P_real hdegR
  have hbI := bilinear_collision_union_bound P_ideal hdegI
  have hcard_univ : ((Finset.univ : Finset (Fin m → ZMod r)).card : ℚ) = (r : ℚ) ^ m := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card r]
    push_cast
    rfl
  by_cases hb0 : dec mat0 = true
  · have hR_ge : 1 - ((Finset.univ.filter (fun x => accidentalCollision P_real x)).card : ℚ) / ((r : ℚ) ^ m) ≤ pR := by
      have hsub : Finset.univ.filter (fun x => ¬ accidentalCollision P_real x) ⊆
          Finset.univ.filter (fun x => dec (matR x) = true) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [hR_good x hx, hb0]
      have hcomp : ((Finset.univ.filter (fun x => ¬ accidentalCollision P_real x)).card : ℚ) +
          ((Finset.univ.filter (fun x => accidentalCollision P_real x)).card : ℚ) = (r : ℚ) ^ m := by
        have hdisj : Disjoint (Finset.univ.filter (fun x => ¬ accidentalCollision P_real x))
            (Finset.univ.filter (fun x => accidentalCollision P_real x)) := by
          rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hun : Finset.univ.filter (fun x => ¬ accidentalCollision P_real x) ∪
            Finset.univ.filter (fun x => accidentalCollision P_real x) = Finset.univ := by
          ext x
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact (em (accidentalCollision P_real x)).symm
        have hnat : (Finset.univ.filter (fun x => ¬ accidentalCollision P_real x)).card +
            (Finset.univ.filter (fun x => accidentalCollision P_real x)).card =
            (Finset.univ : Finset (Fin m → ZMod r)).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hun]
        rw [← hcard_univ]; exact_mod_cast hnat
      have hle : ((Finset.univ.filter (fun x => ¬ accidentalCollision P_real x)).card : ℚ) ≤
          ((Finset.univ.filter (fun x => dec (matR x) = true)).card : ℚ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      have hdiv_le := div_le_div_of_nonneg_right hle (le_of_lt hrm_pos)
      have h1 : ((Finset.univ.filter (fun x => ¬ accidentalCollision P_real x)).card : ℚ) / ((r : ℚ) ^ m) =
          1 - ((Finset.univ.filter (fun x => accidentalCollision P_real x)).card : ℚ) / ((r : ℚ) ^ m) := by
        have hrm0 : (r : ℚ) ^ m ≠ 0 := ne_of_gt hrm_pos
        field_simp [hrm0]; linarith
      linarith
    have hI_ge : 1 - ((Finset.univ.filter (fun x => accidentalCollision P_ideal x)).card : ℚ) / ((r : ℚ) ^ m) ≤ pI := by
      have hsub : Finset.univ.filter (fun x => ¬ accidentalCollision P_ideal x) ⊆
          Finset.univ.filter (fun x => dec (matI x) = true) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [hI_good x hx, hb0]
      have hcomp : ((Finset.univ.filter (fun x => ¬ accidentalCollision P_ideal x)).card : ℚ) +
          ((Finset.univ.filter (fun x => accidentalCollision P_ideal x)).card : ℚ) = (r : ℚ) ^ m := by
        have hdisj : Disjoint (Finset.univ.filter (fun x => ¬ accidentalCollision P_ideal x))
            (Finset.univ.filter (fun x => accidentalCollision P_ideal x)) := by
          rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hun : Finset.univ.filter (fun x => ¬ accidentalCollision P_ideal x) ∪
            Finset.univ.filter (fun x => accidentalCollision P_ideal x) = Finset.univ := by
          ext x
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact (em (accidentalCollision P_ideal x)).symm
        have hnat : (Finset.univ.filter (fun x => ¬ accidentalCollision P_ideal x)).card +
            (Finset.univ.filter (fun x => accidentalCollision P_ideal x)).card =
            (Finset.univ : Finset (Fin m → ZMod r)).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hun]
        rw [← hcard_univ]; exact_mod_cast hnat
      have hle : ((Finset.univ.filter (fun x => ¬ accidentalCollision P_ideal x)).card : ℚ) ≤
          ((Finset.univ.filter (fun x => dec (matI x) = true)).card : ℚ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      have hdiv_le := div_le_div_of_nonneg_right hle (le_of_lt hrm_pos)
      have h1 : ((Finset.univ.filter (fun x => ¬ accidentalCollision P_ideal x)).card : ℚ) / ((r : ℚ) ^ m) =
          1 - ((Finset.univ.filter (fun x => accidentalCollision P_ideal x)).card : ℚ) / ((r : ℚ) ^ m) := by
        have hrm0 : (r : ℚ) ^ m ≠ 0 := ne_of_gt hrm_pos
        field_simp [hrm0]; linarith
      linarith
    have hR_le1 : pR ≤ 1 := by
      unfold pR
      rw [div_le_one hrm_pos, ← hcard_univ]
      exact Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ _))
    have hI_le1 : pI ≤ 1 := by
      unfold pI
      rw [div_le_one hrm_pos, ← hcard_univ]
      exact Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ _))
    rw [abs_le]
    constructor <;> linarith
  · have hR_le : pR ≤ ((Finset.univ.filter (fun x => accidentalCollision P_real x)).card : ℚ) / ((r : ℚ) ^ m) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hrm_pos)
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      by_contra hno
      rw [hR_good x hno] at hx
      exact hb0 hx
    have hI_le : pI ≤ ((Finset.univ.filter (fun x => accidentalCollision P_ideal x)).card : ℚ) / ((r : ℚ) ^ m) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hrm_pos)
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      by_contra hno
      rw [hI_good x hno] at hx
      exact hb0 hx
    have hR_nn : 0 ≤ pR := div_nonneg (Nat.cast_nonneg _) (le_of_lt hrm_pos)
    have hI_nn : 0 ≤ pI := div_nonneg (Nat.cast_nonneg _) (le_of_lt hrm_pos)
    rw [abs_le]
    constructor <;> linarith

end BilinearUberAssumption

section ConcreteAssumptions

/-- **Theorem 6 (CDH Formal Non-Linearity)**:
Over any prime field `ZMod r`, the CDH target `X_0 * X_1 : MvPolynomial (Fin 2) (ZMod r)`
has total degree `2` and is NEVER equal to any polynomial of total degree `≤ 1`. -/
theorem cdh_not_in_linear_span {r : ℕ} [Fact (Nat.Prime r)]
    (P : MvPolynomial (Fin 2) (ZMod r)) (hdeg : P.totalDegree ≤ 1) :
    P ≠ (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod r)) * MvPolynomial.X 1 := by
  intro heq
  have htd : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod r)) * MvPolynomial.X 1).totalDegree = 2 := by
    have hmon : (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod r)) * MvPolynomial.X 1 =
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) (1 : ZMod r) := by
      simp [MvPolynomial.X]
    rw [hmon, MvPolynomial.totalDegree_monomial _ one_ne_zero]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simp
  rw [heq, htd] at hdeg
  omega

/-- **Theorem 7 (CDH Generic-Group Barrier)**:
Any `M`-polynomial pairing-free generic-group adversary (each polynomial of degree `≤ 1`) has
probability at most `2 * (C(M, 2) + M) / r` of computing `a * b` from `(1, a, b)`. -/
theorem cdh_ggm_barrier {r M : ℕ} [Fact (Nat.Prime r)]
    (P : Fin M → MvPolynomial (Fin 2) (ZMod r))
    (hdegP : ∀ i : Fin M, (P i).totalDegree ≤ 1) :
    let F : MvPolynomial (Fin 2) (ZMod r) := MvPolynomial.X 0 * MvPolynomial.X 1
    ((Finset.univ.filter (fun x : Fin 2 → ZMod r =>
      accidentalCollision P x ∨ targetHit P F x)).card : ℚ) / ((r : ℚ) ^ 2) ≤
      (((Nat.choose M 2 + M : ℕ) : ℚ) * 2) / (r : ℚ) := by
  intro F
  have hdegF : F.totalDegree ≤ 2 := by
    calc F.totalDegree ≤ (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod r)).totalDegree +
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod r)).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ = 1 + 1 := by simp [MvPolynomial.totalDegree_X]
  have h2 := bilinear_uber_computational_bound (d := 2) P F
    (fun i => le_trans (hdegP i) (by norm_num))
    hdegF
    (fun i => cdh_not_in_linear_span (P i) (hdegP i))
  simpa using h2

/-- **Theorem 8 (Gap-DDH Pairing Separation)**:
With a bilinear pairing (`degree ≤ 2`), the single quadratic test polynomial `X_0 * X_1 - X_2`
decides DDH (`x_2 = x_0 * x_1`) with exact probability 1 (zero false positives or negatives). -/
theorem pairing_breaks_ddh_exact {r : ℕ} [Fact (Nat.Prime r)] (x : Fin 3 → ZMod r) :
    MvPolynomial.eval x ((MvPolynomial.X 0 : MvPolynomial (Fin 3) (ZMod r)) * MvPolynomial.X 1 - MvPolynomial.X 2) = 0 ↔
      x 2 = x 0 * x 1 := by
  simp only [map_sub, map_mul, MvPolynomial.eval_X]
  rw [sub_eq_zero, eq_comm]

/-- **Theorem 9 (BDH Formal Non-Quadraticity)**:
Over any prime field `ZMod r`, the Bilinear Diffie-Hellman target `X_0 * X_1 * X_2` has total
degree `3` and is NEVER equal to any polynomial of total degree `≤ 2`. -/
theorem bdh_not_in_degree_two_span {r : ℕ} [Fact (Nat.Prime r)]
    (P : MvPolynomial (Fin 3) (ZMod r)) (hdeg : P.totalDegree ≤ 2) :
    P ≠ (MvPolynomial.X 0 : MvPolynomial (Fin 3) (ZMod r)) * MvPolynomial.X 1 * MvPolynomial.X 2 := by
  intro heq
  have htd : ((MvPolynomial.X 0 : MvPolynomial (Fin 3) (ZMod r)) * MvPolynomial.X 1 * MvPolynomial.X 2).totalDegree = 3 := by
    have hmon : (MvPolynomial.X 0 : MvPolynomial (Fin 3) (ZMod r)) * MvPolynomial.X 1 * MvPolynomial.X 2 =
        MvPolynomial.monomial
          (Finsupp.single (0 : Fin 3) 1 + Finsupp.single (1 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1)
          (1 : ZMod r) := by
      simp [MvPolynomial.X]
    rw [hmon, MvPolynomial.totalDegree_monomial _ one_ne_zero]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simp
  rw [heq, htd] at hdeg
  omega

/-- **Theorem 10 (Bilinear Diffie-Hellman GGM Barrier)**:
Any `M`-polynomial single-pairing generic bilinear-group adversary (each `G_T` polynomial of
`totalDegree ≤ 2`) computes `e(P, P)^(abc)` with probability at most `3 * (C(M, 2) + M) / r`. -/
theorem bdh_bilinear_ggm_barrier {r M : ℕ} [Fact (Nat.Prime r)]
    (P : Fin M → MvPolynomial (Fin 3) (ZMod r))
    (hdegP : ∀ i : Fin M, (P i).totalDegree ≤ 2) :
    let F : MvPolynomial (Fin 3) (ZMod r) := MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
    ((Finset.univ.filter (fun x : Fin 3 → ZMod r =>
      accidentalCollision P x ∨ targetHit P F x)).card : ℚ) / ((r : ℚ) ^ 3) ≤
      (((Nat.choose M 2 + M : ℕ) : ℚ) * 3) / (r : ℚ) := by
  intro F
  have hdegF : F.totalDegree ≤ 3 := by
    have h01 : ((MvPolynomial.X 0 : MvPolynomial (Fin 3) (ZMod r)) * MvPolynomial.X 1).totalDegree ≤ 2 := by
      calc ((MvPolynomial.X 0 : MvPolynomial (Fin 3) (ZMod r)) * MvPolynomial.X 1).totalDegree
        ≤ (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) (ZMod r)).totalDegree +
            (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) (ZMod r)).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ = 2 := by simp [MvPolynomial.totalDegree_X]
    calc F.totalDegree
      ≤ ((MvPolynomial.X 0 : MvPolynomial (Fin 3) (ZMod r)) * MvPolynomial.X 1).totalDegree +
          (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) (ZMod r)).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 2 + 1 := Nat.add_le_add h01 (by simp [MvPolynomial.totalDegree_X])
  have h3 := bilinear_uber_computational_bound (d := 3) P F
    (fun i => le_trans (hdegP i) (by norm_num))
    hdegF
    (fun i => bdh_not_in_degree_two_span (P i) (hdegP i))
  simpa using h3

/-- **Theorem 11 (Boneh-Boyen `t`-SDH Polynomial Non-Identity)**:
In `MvPolynomial (Fin 1) (ZMod r)` (`r` prime), for ANY scalar `c : ZMod r` and ANY polynomial
`R`, `(X_0 + C c) * R ≠ 1`. -/
theorem qsdh_polynomial_nonidentity {r : ℕ} [Fact (Nat.Prime r)]
    (c : ZMod r) (R : MvPolynomial (Fin 1) (ZMod r)) :
    (MvPolynomial.X 0 + MvPolynomial.C c) * R ≠ 1 := by
  intro heq
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 1 => -c)) heq
  simp at hev

/-- **Theorem 12 (Boneh-Boyen `t`-SDH Bilinear GGM Barrier — Matching Cheon's `Ω(√(r / t))` Bound)**:
Given `(1, x, ..., x^t)` in `G_1`, any `M`-polynomial bilinear adversary (forming degree `≤ 2 * t`
polynomials in `G_T`) choosing any scalar `c : ZMod r` succeeds in verifying `(x + c) * R_i(x) = 1`
(solving `t`-SDH) or triggering an accidental collision with probability at most
`(2 * t + 1) * (C(M, 2) + M) / r`, establishing the exact `Ω(√(r / t))` generic-group barrier
matching Cheon's algorithm. -/
theorem qsdh_bilinear_ggm_barrier {r M t : ℕ} [Fact (Nat.Prime r)]
    (c : ZMod r)
    (R : Fin M → MvPolynomial (Fin 1) (ZMod r))
    (hdegR : ∀ i : Fin M, (R i).totalDegree ≤ 2 * t) :
    let P : Fin M → MvPolynomial (Fin 1) (ZMod r) := fun i => (MvPolynomial.X 0 + MvPolynomial.C c) * R i
    ((Finset.univ.filter (fun x : Fin 1 → ZMod r =>
      accidentalCollision P x ∨ targetHit P 1 x)).card : ℚ) / ((r : ℚ) ^ 1) ≤
      (((Nat.choose M 2 + M : ℕ) : ℚ) * ((2 * t + 1 : ℕ) : ℚ)) / (r : ℚ) := by
  intro P
  have hdegXc : ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod r)) + MvPolynomial.C c).totalDegree ≤ 1 := by
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp [MvPolynomial.totalDegree_X]) (by simp))
  have hdegP : ∀ i : Fin M, (P i).totalDegree ≤ 2 * t + 1 := by
    intro i
    dsimp only [P]
    have hm := MvPolynomial.totalDegree_mul ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod r)) + MvPolynomial.C c) (R i)
    have hadd := Nat.add_le_add hdegXc (hdegR i)
    omega
  have hdeg1 : (1 : MvPolynomial (Fin 1) (ZMod r)).totalDegree ≤ 2 * t + 1 := by simp
  exact bilinear_uber_computational_bound (d := 2 * t + 1) P 1 hdegP hdeg1
    (fun i => qsdh_polynomial_nonidentity c (R i))

end ConcreteAssumptions

end BilinearUberGGM
