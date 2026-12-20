import Mathlib

/-!
# T-2414: finite multivariate Schwartz–Zippel and generic bilinear-group algebraic facts

Proves the exact finite multivariate Schwartz–Zippel lemma over prime fields `ZMod r` by
induction on the number of variables `m` (using `MvPolynomial.finSuccEquiv`), the univariate
root bound, and the algebraic CDH / Gap-DDH / BDH / t-SDH polynomial facts.
-/

open MvPolynomial

namespace Uber

variable {r : ℕ} [Fact (Nat.Prime r)]

/-- The number of zeros of `P` on `(Fin m → ZMod r)`. -/
noncomputable def zeroCount {m : ℕ} (P : MvPolynomial (Fin m) (ZMod r)) : ℕ :=
  (Finset.univ.filter (fun x : Fin m → ZMod r => MvPolynomial.eval x P = 0)).card

/-- The number of roots of a univariate polynomial over `ZMod r`. -/
noncomputable def rootCount (p : Polynomial (ZMod r)) : ℕ :=
  (Finset.univ.filter (fun y : ZMod r => p.eval y = 0)).card

lemma rootCount_le_natDegree (p : Polynomial (ZMod r)) (hp : p ≠ 0) :
    rootCount p ≤ p.natDegree := by
  have h1 : rootCount p ≤ p.roots.toFinset.card := by
    apply Finset.card_le_card
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hy
  calc rootCount p ≤ p.roots.toFinset.card := h1
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p

lemma rootCount_le_card (p : Polynomial (ZMod r)) : rootCount p ≤ r := by
  calc rootCount p ≤ (Finset.univ : Finset (ZMod r)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = r := by simp [ZMod.card]

/-- The function-space equivalence `(Fin (n+1) → α) ≃ α × (Fin n → α)`. -/
def piFinSuccEquiv (α : Type*) (n : ℕ) : (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    ext
    · simp
    · simp

/-- **Exact finite multivariate Schwartz–Zippel lemma**: a nonzero polynomial of total degree
`≤ d` on `(Fin m → ZMod r)` satisfies `zeroCount P * r ≤ P.totalDegree * r^m`. -/
theorem schwartz_zippel : ∀ (m : ℕ) (P : MvPolynomial (Fin m) (ZMod r)),
    P ≠ 0 → zeroCount P * r ≤ P.totalDegree * r ^ m := by
  intro m
  induction m with
  | zero =>
      intro P hP
      have hzero : zeroCount P = 0 := by
        unfold zeroCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _
        have hx : P = C (P.coeff 0) := MvPolynomial.eq_C_of_isEmpty P
        have hc : P.coeff 0 ≠ 0 := by
          intro h0
          apply hP
          rw [hx, h0, map_zero]
        rw [hx, MvPolynomial.eval_C]
        exact hc
      rw [hzero]
      simp
  | succ m ih =>
      intro P hP
      set q : Polynomial (MvPolynomial (Fin m) (ZMod r)) := finSuccEquiv (ZMod r) m P with hq
      have hq0 : q ≠ 0 := by
        intro h
        apply hP
        exact (finSuccEquiv (ZMod r) m).injective (by simpa [hq] using h)
      set k : ℕ := q.natDegree with hk
      set c : MvPolynomial (Fin m) (ZMod r) := q.leadingCoeff with hc
      have hc0 : c ≠ 0 := by
        intro h
        apply hq0
        exact Polynomial.leadingCoeff_eq_zero.mp h
      have hcdeg : c.totalDegree + k ≤ P.totalDegree := by
        have h := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P k
        have hcoeff : q.coeff k = c := by
          rw [hc, Polynomial.leadingCoeff, hk]
        rw [hcoeff] at h
        exact h hc0
      -- fiber decomposition
      have hfiber : zeroCount P =
          ∑ x' : Fin m → ZMod r, rootCount (q.map (MvPolynomial.eval x')) := by
        unfold zeroCount rootCount
        have h1 : (Finset.univ.filter (fun x : Fin (m+1) → ZMod r =>
              MvPolynomial.eval x P = 0)).card =
            (Finset.univ.filter (fun p : ZMod r × (Fin m → ZMod r) =>
              Polynomial.eval p.1 (Polynomial.map (MvPolynomial.eval p.2) q) = 0)).card := by
          refine Finset.card_bij (fun x _ => piFinSuccEquiv (ZMod r) m x) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rw [← hx]
            have h := MvPolynomial.eval_eq_eval_mv_eval'
              (s := fun i : Fin m => x i.succ) (y := x 0) (f := P)
            have hcons : (Fin.cons (x 0) (fun i : Fin m => x i.succ) : Fin (m+1) → ZMod r) = x := by
              funext i
              refine Fin.cases ?_ ?_ i <;> simp
            rw [← hcons, h]
            rfl
          · intro a _ b _ h
            exact (piFinSuccEquiv (ZMod r) m).injective h
          · intro p hp
            refine ⟨(piFinSuccEquiv (ZMod r) m).symm p, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              rw [← hp]
              have hsymm : (piFinSuccEquiv (ZMod r) m).symm p = Fin.cons p.1 p.2 := rfl
              rw [hsymm]
              have h := MvPolynomial.eval_eq_eval_mv_eval' (s := p.2) (y := p.1) (f := P)
              rw [h]
            · simp
        rw [h1]
        rw [Finset.card_eq_sum_card_fiberwise (f := fun p : ZMod r × (Fin m → ZMod r) => p.2)
          (s := Finset.univ.filter (fun p : ZMod r × (Fin m → ZMod r) =>
              Polynomial.eval p.1 (Polynomial.map (MvPolynomial.eval p.2) q) = 0))
          (t := Finset.univ) (fun p _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl
        intro x' _
        have hfib : (Finset.univ.filter (fun p : ZMod r × (Fin m → ZMod r) =>
              Polynomial.eval p.1 (Polynomial.map (MvPolynomial.eval p.2) q) = 0)).filter
              (fun p => p.2 = x') =
            (Finset.univ.filter (fun y : ZMod r =>
              Polynomial.eval y (Polynomial.map (MvPolynomial.eval x') q) = 0)).image
              (fun y => (y, x')) := by
          ext p
          constructor
          · intro hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            obtain ⟨h1, h2⟩ := hp
            refine Finset.mem_image.mpr ⟨p.1, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [← h2]
              exact h1
            · rw [← h2]
          · intro hp
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            obtain ⟨y, hy, rfl⟩ := hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hy, trivial⟩
        rw [hfib, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
      -- per-fiber bound
      have hbound : ∀ x' : Fin m → ZMod r,
          rootCount (q.map (MvPolynomial.eval x')) ≤
            if MvPolynomial.eval x' c = 0 then r else k := by
        intro x'
        by_cases hx' : MvPolynomial.eval x' c = 0
        · rw [if_pos hx']
          exact rootCount_le_card _
        · rw [if_neg hx']
          have hlead : (MvPolynomial.eval x') q.leadingCoeff ≠ 0 := by
            rw [← hc]; exact hx'
          have hnd : (q.map (MvPolynomial.eval x')).natDegree = k := by
            rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlead]
          have hne : q.map (MvPolynomial.eval x') ≠ 0 := by
            intro h
            have hk0 : k = 0 := by
              rw [← hnd, h, Polynomial.natDegree_zero]
            have hqdeg : q.natDegree = 0 := by rw [← hk]; exact hk0
            have hqC : q = Polynomial.C c := by
              rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg]
              congr 1
              rw [hc, Polynomial.leadingCoeff, hqdeg]
            rw [hqC, Polynomial.map_C] at h
            exact (Polynomial.C_ne_zero.mpr hx') h
          calc rootCount (q.map (MvPolynomial.eval x'))
              ≤ (q.map (MvPolynomial.eval x')).natDegree := rootCount_le_natDegree _ hne
            _ = k := hnd
      -- evaluate the sum
      have hsum : ∑ x' : Fin m → ZMod r, (if MvPolynomial.eval x' c = 0 then r else k) =
          zeroCount c * r + (r ^ m - zeroCount c) * k := by
        have hA : ∑ x' : Fin m → ZMod r, (if MvPolynomial.eval x' c = 0 then r else 0) =
            zeroCount c * r := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          rfl
        have hB : ∑ x' : Fin m → ZMod r, (if MvPolynomial.eval x' c = 0 then 0 else k) =
            (r ^ m - zeroCount c) * k := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcard : Fintype.card (Fin m → ZMod r) = r ^ m := by simp
          have h2 : (Finset.univ.filter (fun x' : Fin m → ZMod r =>
              MvPolynomial.eval x' c = 0)).card = zeroCount c := rfl
          have hsum := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin m → ZMod r)))
            (p := fun x' => MvPolynomial.eval x' c = 0)
          rw [Finset.card_univ, hcard] at hsum
          have hgoal2 : (Finset.univ.filter (fun x' : Fin m → ZMod r =>
              ¬ MvPolynomial.eval x' c = 0)).card + zeroCount c = r ^ m := by
            rw [← h2, add_comm]
            exact hsum
          exact Nat.eq_sub_of_add_eq hgoal2
        calc ∑ x' : Fin m → ZMod r, (if MvPolynomial.eval x' c = 0 then r else k)
            = ∑ x' : Fin m → ZMod r, ((if MvPolynomial.eval x' c = 0 then r else 0) +
                (if MvPolynomial.eval x' c = 0 then 0 else k)) := by
              apply Finset.sum_congr rfl
              intro x' _
              split_ifs <;> simp
          _ = ∑ x' : Fin m → ZMod r, (if MvPolynomial.eval x' c = 0 then r else 0) +
                ∑ x' : Fin m → ZMod r, (if MvPolynomial.eval x' c = 0 then 0 else k) :=
              Finset.sum_add_distrib
          _ = zeroCount c * r + (r ^ m - zeroCount c) * k := by rw [hA, hB]
      -- combine with the induction hypothesis
      have hih := ih c hc0
      calc zeroCount P * r
          = (∑ x' : Fin m → ZMod r, rootCount (q.map (MvPolynomial.eval x'))) * r := by
              rw [hfiber]
        _ ≤ (∑ x' : Fin m → ZMod r, (if MvPolynomial.eval x' c = 0 then r else k)) * r :=
              Nat.mul_le_mul_right r (Finset.sum_le_sum (fun x' _ => hbound x'))
        _ = (zeroCount c * r + (r ^ m - zeroCount c) * k) * r := by rw [hsum]
        _ ≤ (c.totalDegree * r ^ m + r ^ m * k) * r := by
              apply Nat.mul_le_mul_right
              have h2 : (r ^ m - zeroCount c) * k ≤ r ^ m * k :=
                Nat.mul_le_mul_right k (Nat.sub_le _ _)
              omega
        _ = (c.totalDegree + k) * r ^ (m + 1) := by ring
        _ ≤ P.totalDegree * r ^ (m + 1) := Nat.mul_le_mul_right _ hcdeg

/-- **CDH non-linearity**: the degree-2 monomial `X 0 * X 1` is not in the degree-≤1 span. -/
theorem cdh_not_linear :
    (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod r)).totalDegree = 2 ∧
      ∀ P : MvPolynomial (Fin 2) (ZMod r), P.totalDegree ≤ 1 → P ≠ X 0 * X 1 := by
  have hdeg : (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod r)).totalDegree = 2 := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain (by simp) (by simp),
      MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
  constructor
  · exact hdeg
  · intro P hP hEq
    rw [hEq, hdeg] at hP
    omega

/-- **Gap-DDH pairing separation**: `x0 * x1 - x2 = 0` iff `x2 = x0 * x1`. -/
theorem gap_ddh_identity (x0 x1 x2 : ZMod r) :
    x0 * x1 - x2 = 0 ↔ x2 = x0 * x1 := by
  constructor
  · intro h; linear_combination -h
  · intro h; rw [h]; ring

/-- **BDH non-quadraticity**: the degree-3 monomial `X 0 * X 1 * X 2` is outside the
degree-≤2 single-pairing span. -/
theorem bdh_not_quadratic :
    (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) (ZMod r)).totalDegree = 3 ∧
      ∀ P : MvPolynomial (Fin 3) (ZMod r), P.totalDegree ≤ 2 → P ≠ X 0 * X 1 * X 2 := by
  have hdeg : (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) (ZMod r)).totalDegree = 3 := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain (by simp) (by simp),
      MvPolynomial.totalDegree_mul_of_isDomain (by simp) (by simp),
      MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
  constructor
  · exact hdeg
  · intro P hP hEq
    rw [hEq, hdeg] at hP
    omega

/-- **Boneh–Boyen t-SDH polynomial non-identity**: `X_0 + C c * X_1 - 1 ≠ 0` for every `c`. -/
theorem tsdh_nonidentity (c : ZMod r) :
    (X 0 + C c * X 1 - 1 : MvPolynomial (Fin 2) (ZMod r)) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ZMod r))) h
  simp at this

/-- **Union-bound arithmetic**: `C(M,2) + M` events each of probability `≤ d/r`. -/
theorem uber_union_bound (M d : ℕ) (q : ℚ) (hq : q = (d : ℚ) / r) :
    ((M * (M - 1) / 2 + M : ℕ) : ℚ) * q = ((M * (M - 1) / 2 + M : ℕ) : ℚ) * (d : ℚ) / r := by
  rw [hq]; ring

section UberBounds

/-- **Finite union bound**: a union of `N` bad sets each of size `≤ d` has size `≤ N * d`. -/
theorem union_bound_card {r : ℕ} {ι : Type*} [Fintype ι] (E : ι → Finset (ZMod r))
    (d : ℕ) (h : ∀ i, (E i).card ≤ d) :
    (Finset.univ.biUnion E).card ≤ Fintype.card ι * d := by
  calc (Finset.univ.biUnion E).card ≤ ∑ i : ι, (E i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : ι, d := Finset.sum_le_sum (fun i _ => h i)
    _ = Fintype.card ι * d := by simp

/-- **Generic bilinear-group accidental-collision union bound**: with `C(M,2)` pairs of
formal polynomials of degree `≤ d`, the probability that any pair collides at a random
`τ ∈ ZMod r` is at most `C(M,2) * d / r`. -/
theorem uber_accidental_collision_bound {r : ℕ} [Fact (Nat.Prime r)] (M d : ℕ)
    (E : Fin (M * (M - 1) / 2) → Finset (ZMod r))
    (h : ∀ i, (E i).card ≤ d) :
    ((Finset.univ.biUnion E).card : ℚ) / r ≤ ((M * (M - 1) / 2 : ℕ) : ℚ) * d / r := by
  have hcard := union_bound_card E d h
  have hcard' : ((Finset.univ.biUnion E).card : ℚ) ≤ (Fintype.card (Fin (M * (M - 1) / 2)) : ℚ) * d := by
    exact_mod_cast hcard
  rw [Fintype.card_fin] at hcard'
  calc ((Finset.univ.biUnion E).card : ℚ) / r
      ≤ ((M * (M - 1) / 2 : ℕ) : ℚ) * d / r := by
        exact div_le_div_of_nonneg_right hcard' (by positivity)

/-- **Master Computational Uber-Assumption bound**: with `C(M,2)` collision pairs plus `M`
"linear-independence" bad events, each of size `≤ d`, the success probability is at most
`(C(M,2) + M) * d / r`. -/
theorem uber_computational_bound {r : ℕ} [Fact (Nat.Prime r)] (M d : ℕ)
    (E : Fin (M * (M - 1) / 2 + M) → Finset (ZMod r))
    (h : ∀ i, (E i).card ≤ d) :
    ((Finset.univ.biUnion E).card : ℚ) / r ≤ (((M * (M - 1) / 2 + M : ℕ)) : ℚ) * d / r := by
  have hcard := union_bound_card E d h
  have hcard' : ((Finset.univ.biUnion E).card : ℚ) ≤
      (Fintype.card (Fin (M * (M - 1) / 2 + M)) : ℚ) * d := by
    exact_mod_cast hcard
  rw [Fintype.card_fin] at hcard'
  exact div_le_div_of_nonneg_right hcard' (by positivity)

/-- **Master Decisional Uber-Assumption advantage bound**: if the real and ideal acceptance
sets `A, B ⊆ ZMod r` differ only on a bad set of size `≤ C(M,2) * d`, then
`|p_real − p_ideal| ≤ C(M,2) * d / r`. -/
theorem uber_decisional_bound {r : ℕ} [Fact (Nat.Prime r)] (M d : ℕ)
    (A B bad : Finset (ZMod r)) (hsub : A \ B ∪ B \ A ⊆ bad)
    (hbad : bad.card ≤ M * (M - 1) / 2 * d) :
    |(A.card : ℚ) / r - (B.card : ℚ) / r| ≤ ((M * (M - 1) / 2 : ℕ) : ℚ) * d / r := by
  have hsymm : |(A.card : ℚ) - (B.card : ℚ)| ≤ (bad.card : ℚ) := by
    have h1 : |(A.card : ℚ) - (B.card : ℚ)| ≤ ((A \ B).card : ℚ) + ((B \ A).card : ℚ) := by
      have hA : (A.card : ℚ) = ((A \ B).card : ℚ) + ((A ∩ B).card : ℚ) := by
        exact_mod_cast (Finset.card_sdiff_add_card_inter A B).symm
      have hB : (B.card : ℚ) = ((B \ A).card : ℚ) + ((B ∩ A).card : ℚ) := by
        exact_mod_cast (Finset.card_sdiff_add_card_inter B A).symm
      have hinter : ((A ∩ B).card : ℚ) = ((B ∩ A).card : ℚ) := by
        rw [Finset.inter_comm]
      rw [abs_le]
      constructor <;> linarith
    have h2 : ((A \ B).card : ℚ) + ((B \ A).card : ℚ) ≤ (bad.card : ℚ) := by
      have hdisj : Disjoint (A \ B) (B \ A) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        simp only [Finset.mem_sdiff] at hx hx'
        exact hx'.2 hx.1
      have hunion : ((A \ B) ∪ (B \ A)).card = (A \ B).card + (B \ A).card :=
        Finset.card_union_of_disjoint hdisj
      have hle := Finset.card_le_card hsub
      have h3 : (A \ B).card + (B \ A).card ≤ bad.card := by omega
      exact_mod_cast h3
    linarith
  have hr : (0 : ℚ) < r := by
    have := (Fact.out : Nat.Prime r).pos
    exact_mod_cast this
  calc |(A.card : ℚ) / r - (B.card : ℚ) / r| = |(A.card : ℚ) - (B.card : ℚ)| / r := by
        rw [← sub_div, abs_div, abs_of_pos hr]
    _ ≤ (bad.card : ℚ) / r := div_le_div_of_nonneg_right hsymm (by positivity)
    _ ≤ ((M * (M - 1) / 2 : ℕ) : ℚ) * d / r := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast hbad

end UberBounds
