import Mathlib

/-!
# Descartes' Rule of Signs (1637)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `signChanges_parity`: For any nonempty list of nonzero real numbers with first element `a` and
   last element `b`, `signChanges l % 2 = if a * b < 0 then 1 else 0`.
2. `posRootCount_le_derivative_succ`: Generalized Rolle's Theorem for real polynomials — for every
   nonzero `p : ℝ[X]`, `posRootCount p ≤ posRootCount (Polynomial.derivative p) + 1`.
3. `posRootCount_parity`: For every `p : ℝ[X]` with `p.coeff 0 ≠ 0`,
   `posRootCount p % 2 = if p.coeff 0 * p.leadingCoeff < 0 then 1 else 0`.
4. `descartes_rule_of_signs`: **Descartes' Rule of Signs (1637)** — for EVERY real polynomial
   `p : ℝ[X]`:
   - `posRootCount p ≤ polySignChanges p` (number of positive real roots counted with multiplicity
     never exceeds the number of sign variations of its nonzero coefficients);
   - `2 ∣ (polySignChanges p - posRootCount p)` (the difference is always an even nonnegative integer!).
5. `descartes_rule_of_signs_negative`: Corollary for negative roots via `p(-X)`.
-/

namespace DescartesRuleOfSigns

open Polynomial Finset
open scoped Classical

noncomputable section

/-- Number of sign changes between consecutive elements of a real list. -/
def signChanges : List ℝ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a * b < 0 then 1 else 0) + signChanges (b :: rest)

/-- Ordered list of nonzero coefficients of `p : ℝ[X]` from degree `0` to `p.natDegree`. -/
def nonzeroCoeffs (p : ℝ[X]) : List ℝ :=
  ((List.range (p.natDegree + 1)).map p.coeff).filter (fun c => decide (c ≠ 0))

/-- Number of sign variations among the nonzero coefficients of `p`. -/
def polySignChanges (p : ℝ[X]) : ℕ :=
  signChanges (nonzeroCoeffs p)

/-- Number of positive real roots of `p`, counted with multiplicity. -/
def posRootCount (p : ℝ[X]) : ℕ :=
  (p.roots.filter (fun r => 0 < r)).card

/-- Parity of `signChanges` depends solely on the product of the first and last nonzero entries. -/
theorem signChanges_parity :
    ∀ (l : List ℝ) (a b : ℝ),
      (∀ x ∈ l, x ≠ 0) → l.head? = some a → l.getLast? = some b →
      signChanges l % 2 = if a * b < 0 then 1 else 0 := by
  intro l
  induction l with
  | nil => intro _ _ _ h; simp at h
  | cons x rest ih =>
    intro a b hnz hhead hlast
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst x
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst b
      have hpos : ¬ (a * a < 0) := not_lt.mpr (mul_self_nonneg a)
      simp [signChanges, hpos]
    | cons y ys =>
      have ha : a ≠ 0 := hnz a List.mem_cons_self
      have hy : y ≠ 0 := hnz y (List.mem_cons_of_mem a List.mem_cons_self)
      have hb : b ≠ 0 := by
        have hmem : b ∈ y :: ys := List.mem_of_getLast? (by simpa using hlast)
        exact hnz b (List.mem_cons_of_mem a hmem)
      have hih := ih y b (fun z hz => hnz z (List.mem_cons_of_mem a hz)) rfl (by simpa using hlast)
      simp only [signChanges]
      rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
      rcases lt_or_gt_of_ne hy with hy_neg | hy_pos <;>
      rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
      · have h1 : ¬ (a * y < 0) := by nlinarith
        have h2 : ¬ (y * b < 0) := by nlinarith
        have h3 : ¬ (a * b < 0) := by nlinarith
        simp only [h1, h2, h3, ↓reduceIte, zero_add] at hih ⊢; exact hih
      · have h1 : ¬ (a * y < 0) := by nlinarith
        have h2 : y * b < 0 := by nlinarith
        have h3 : a * b < 0 := by nlinarith
        simp only [h1, h2, h3, ↓reduceIte, zero_add] at hih ⊢; exact hih
      · have h1 : a * y < 0 := by nlinarith
        have h2 : y * b < 0 := by nlinarith
        have h3 : ¬ (a * b < 0) := by nlinarith
        simp only [h1, h2, h3, ↓reduceIte] at hih ⊢; omega
      · have h1 : a * y < 0 := by nlinarith
        have h2 : ¬ (y * b < 0) := by nlinarith
        have h3 : a * b < 0 := by nlinarith
        simp only [h1, h2, h3, ↓reduceIte] at hih ⊢; omega
      · have h1 : a * y < 0 := by nlinarith
        have h2 : ¬ (y * b < 0) := by nlinarith
        have h3 : a * b < 0 := by nlinarith
        simp only [h1, h2, h3, ↓reduceIte] at hih ⊢; omega
      · have h1 : a * y < 0 := by nlinarith
        have h2 : y * b < 0 := by nlinarith
        have h3 : ¬ (a * b < 0) := by nlinarith
        simp only [h1, h2, h3, ↓reduceIte] at hih ⊢; omega
      · have h1 : ¬ (a * y < 0) := by nlinarith
        have h2 : y * b < 0 := by nlinarith
        have h3 : a * b < 0 := by nlinarith
        simp only [h1, h2, h3, ↓reduceIte, zero_add] at hih ⊢; exact hih
      · have h1 : ¬ (a * y < 0) := by nlinarith
        have h2 : ¬ (y * b < 0) := by nlinarith
        have h3 : ¬ (a * b < 0) := by nlinarith
        simp only [h1, h2, h3, ↓reduceIte, zero_add] at hih ⊢; exact hih

private def SameSignList : List ℝ → List ℝ → Prop
  | [], [] => True
  | a :: as, b :: bs => (∃ c : ℝ, 0 < c ∧ b = c * a) ∧ SameSignList as bs
  | _, _ => False

private lemma signChanges_of_sameSignList :
    ∀ (l₁ l₂ : List ℝ), SameSignList l₁ l₂ → signChanges l₁ = signChanges l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons _ _ => exact h.elim
  | cons a as ih =>
    intro l₂ h
    cases l₂ with
    | nil => exact h.elim
    | cons b bs =>
      rcases h with ⟨⟨c₁, hc₁, rfl⟩, htail⟩
      cases as with
      | nil =>
        cases bs with
        | nil => rfl
        | cons _ _ => exact htail.elim
      | cons a₂ as₂ =>
        cases bs with
        | nil => exact htail.elim
        | cons b₂ bs₂ =>
          rcases htail with ⟨⟨c₂, hc₂, rfl⟩, hrest⟩
          have hih := ih (c₂ * a₂ :: bs₂) ⟨⟨c₂, hc₂, rfl⟩, hrest⟩
          simp only [signChanges, hih]
          have hiff : (a * a₂ < 0) ↔ ((c₁ * a) * (c₂ * a₂) < 0) := by
            have heq : (c₁ * a) * (c₂ * a₂) = (c₁ * c₂) * (a * a₂) := by ring
            rw [heq]
            have hcp : 0 < c₁ * c₂ := mul_pos hc₁ hc₂
            constructor
            · intro hneg; exact mul_neg_of_pos_of_neg hcp hneg
            · intro hneg
              by_contra hnn
              have : 0 ≤ (c₁ * c₂) * (a * a₂) := mul_nonneg (le_of_lt hcp) (not_lt.mp hnn)
              linarith
          simp only [hiff]

private lemma nonzeroCoeffs_mul_X (p : ℝ[X]) :
    nonzeroCoeffs (Polynomial.X * p) = nonzeroCoeffs p := by
  by_cases hp : p = 0
  · subst hp; simp [nonzeroCoeffs]
  · have hdeg : (Polynomial.X * p).natDegree = p.natDegree + 1 := by
      rw [Polynomial.natDegree_X_mul hp]
    unfold nonzeroCoeffs
    rw [hdeg, List.range_succ_eq_map, List.map_cons, Polynomial.coeff_X_mul_zero]
    simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hmap : ((List.range (p.natDegree + 1)).map Nat.succ).map (Polynomial.X * p).coeff =
        (List.range (p.natDegree + 1)).map p.coeff := by
      rw [List.map_map]
      refine List.map_congr_left fun k _ => ?_
      simp [Polynomial.coeff_X_mul]
    rw [hmap]

private lemma filter_sameSignList (f g : ℕ → ℝ) (hpos : ∀ k, ∃ c : ℝ, 0 < c ∧ g k = c * f k) :
    ∀ l : List ℕ,
      SameSignList ((l.map f).filter (fun x => decide (x ≠ 0)))
                   ((l.map g).filter (fun x => decide (x ≠ 0))) := by
  intro l
  induction l with
  | nil => trivial
  | cons k ks ih =>
    obtain ⟨c, hc, hgk⟩ := hpos k
    have hnz : (g k ≠ 0) ↔ (f k ≠ 0) := by
      rw [hgk, mul_ne_zero_iff]
      exact ⟨fun h => h.2, fun h => ⟨ne_of_gt hc, h⟩⟩
    simp only [List.map_cons, List.filter_cons]
    by_cases hfk : f k = 0
    · have hgk0 : g k = 0 := by rw [hgk, hfk, mul_zero]
      simp only [hfk, hgk0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · have hgk_ne : g k ≠ 0 := hnz.mpr hfk
      simp only [hfk, hgk_ne, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      exact ⟨⟨c, hc, hgk⟩, ih⟩

private lemma polySignChanges_derivative_le (p : ℝ[X]) (hc0 : p.coeff 0 ≠ 0) (hdeg : 0 < p.natDegree) :
    polySignChanges (Polynomial.derivative p) ≤ polySignChanges p := by
  have hp_ne : p ≠ 0 := fun h => hc0 (by simp [h])
  have hderiv_deg : (Polynomial.derivative p).natDegree = p.natDegree - 1 := by
    refine le_antisymm (Polynomial.natDegree_derivative_le p) ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [Polynomial.coeff_derivative]
    have hsub : p.natDegree - 1 + 1 = p.natDegree := Nat.sub_add_cancel hdeg
    rw [hsub]
    have h1 : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
    have h2 : ((p.natDegree - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    exact mul_ne_zero h1 h2
  have hlist_p : nonzeroCoeffs p =
      p.coeff 0 :: (((List.range p.natDegree).map (fun k => p.coeff (k + 1))).filter (fun x => decide (x ≠ 0))) := by
    unfold nonzeroCoeffs
    rw [List.range_succ_eq_map, List.map_cons, List.filter_cons]
    simp only [hc0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_map]
    rfl
  have hsame : SameSignList
      (((List.range p.natDegree).map (fun k => p.coeff (k + 1))).filter (fun x => decide (x ≠ 0)))
      (nonzeroCoeffs (Polynomial.derivative p)) := by
    unfold nonzeroCoeffs
    have hlen : (Polynomial.derivative p).natDegree + 1 = p.natDegree := by omega
    rw [hlen]
    refine filter_sameSignList (fun k => p.coeff (k + 1)) (Polynomial.derivative p).coeff ?_ _
    intro k
    refine ⟨((k + 1 : ℕ) : ℝ), Nat.cast_pos.mpr (Nat.succ_pos k), ?_⟩
    rw [Polynomial.coeff_derivative, mul_comm]
    push_cast
    rfl
  have hsc_tail : signChanges (((List.range p.natDegree).map (fun k => p.coeff (k + 1))).filter (fun x => decide (x ≠ 0))) =
      polySignChanges (Polynomial.derivative p) :=
    signChanges_of_sameSignList _ _ hsame
  unfold polySignChanges at hsc_tail ⊢
  rw [hlist_p]
  cases ht : (((List.range p.natDegree).map (fun k => p.coeff (k + 1))).filter (fun x => decide (x ≠ 0))) with
  | nil =>
    rw [ht] at hsc_tail
    simp only [signChanges] at hsc_tail ⊢
    omega
  | cons b bs =>
    rw [ht] at hsc_tail
    simp only [signChanges] at hsc_tail ⊢
    omega

private lemma poly_hasDerivAt (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t => p.eval t) ((Polynomial.derivative p).eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hfun : (fun t : ℝ => (p + q).eval t) = (fun t => p.eval t) + (fun t => q.eval t) := by
      ext t; simp [Polynomial.eval_add]
    rw [hfun, Polynomial.derivative_add, Polynomial.eval_add]
    exact ihp.add ihq
  | monomial n a =>
    have hpow : HasDerivAt (fun t : ℝ => t ^ n) ((n : ℝ) * x ^ (n - 1)) x := hasDerivAt_pow n x
    have hmul : HasDerivAt (fun t : ℝ => a * t ^ n) (a * ((n : ℝ) * x ^ (n - 1))) x :=
      hpow.const_mul a
    have hfun : (fun t : ℝ => (Polynomial.monomial n a).eval t) = fun t => a * t ^ n := by
      ext t; simp [Polynomial.eval_monomial]
    have hder : (Polynomial.derivative (Polynomial.monomial n a)).eval x = a * ((n : ℝ) * x ^ (n - 1)) := by
      rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]
      ring
    rw [hfun, hder]
    exact hmul

private lemma rootMultiplicity_sub_one_le_deriv (p : ℝ[X]) (hdp : Polynomial.derivative p ≠ 0) (r : ℝ) :
    p.rootMultiplicity r - 1 ≤ (Polynomial.derivative p).rootMultiplicity r := by
  cases hm : p.rootMultiplicity r with
  | zero => simp
  | succ k =>
    have hdvd : (Polynomial.X - Polynomial.C r) ^ (k + 1) ∣ p := by
      rw [← hm]
      exact Polynomial.pow_rootMultiplicity_dvd p r
    rcases hdvd with ⟨q, hq⟩
    have hderiv_dvd : (Polynomial.X - Polynomial.C r) ^ k ∣ Polynomial.derivative p := by
      refine ⟨Polynomial.C ((k + 1 : ℕ) : ℝ) * q + (Polynomial.X - Polynomial.C r) * Polynomial.derivative q, ?_⟩
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
      have hpow : (Polynomial.X - Polynomial.C r) ^ (k + 1) =
          (Polynomial.X - Polynomial.C r) ^ k * (Polynomial.X - Polynomial.C r) := pow_succ _ k
      rw [hpow]
      push_cast
      ring
    exact (Polynomial.le_rootMultiplicity_iff hdp).mpr hderiv_dvd

/-- **Generalized Rolle's Theorem for Positive Real Roots**:
    For every nonzero real polynomial `p : ℝ[X]`,
    `posRootCount p ≤ posRootCount (Polynomial.derivative p) + 1`. -/
theorem posRootCount_le_derivative_succ (p : ℝ[X]) (hp : p ≠ 0) :
    posRootCount p ≤ posRootCount (Polynomial.derivative p) + 1 := by
  by_cases hdeg0 : p.natDegree = 0
  · have hroots : p.roots = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      exact Polynomial.roots_C _
    simp [posRootCount, hroots]
  have hdeg : 0 < p.natDegree := Nat.pos_of_ne_zero hdeg0
  have hdp : Polynomial.derivative p ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : ℝ[X] => q.coeff (p.natDegree - 1)) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg] at hc
    have h1 : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    have h2 : ((p.natDegree - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    exact mul_ne_zero h1 h2 hc
  let S : Finset ℝ := (p.roots.filter (fun r => 0 < r)).toFinset
  have hpos_sum : posRootCount p = ∑ r ∈ S, p.rootMultiplicity r := by
    unfold posRootCount
    rw [← Multiset.toFinset_sum_count_eq]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_pos : 0 < r := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hr)).2
    rw [Multiset.count_filter_of_pos hr_pos, Polynomial.count_roots]
  by_cases hS : S.card = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    rw [hpos_sum, hSe, Finset.sum_empty]
    omega
  have hm_pos : 1 ≤ S.card := Nat.pos_of_ne_zero hS
  let L : List ℝ := S.sort (· ≤ ·)
  have hL_len : L.length = S.card := Finset.length_sort (· ≤ ·)
  have hL_nd : L.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hL_pw : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hL_lt : ∀ i j : Fin L.length, i < j → L[i.val] < L[j.val] := by
    intro i j hij
    have hle : L[i.val] ≤ L[j.val] := List.pairwise_iff_getElem.mp hL_pw i.val j.val i.isLt j.isLt hij
    have hne : L[i.val] ≠ L[j.val] := fun heq => by
      have := (List.nodup_iff_injective_getElem.mp hL_nd) (a₁ := i) (a₂ := j) heq
      exact ne_of_lt hij this
    exact lt_of_le_of_ne hle hne
  have hL_mem_S : ∀ i : Fin L.length, L[i.val] ∈ S := fun i =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.isLt)
  -- For each adjacent pair (L[i], L[i+1]), Rolle's theorem gives a critical point c_i ∈ (L[i], L[i+1])
  have hrolle : ∀ i : Fin (S.card - 1),
      ∃ c : ℝ, L[i.val]'(by omega) < c ∧ c < L[i.val + 1]'(by omega) ∧
        (Polynomial.derivative p).IsRoot c := by
    intro i
    have hi1 : i.val < L.length := by omega
    have hi2 : i.val + 1 < L.length := by omega
    have hlt : L[i.val]'hi1 < L[i.val + 1]'hi2 := hL_lt ⟨i.val, hi1⟩ ⟨i.val + 1, hi2⟩ (by simp)
    have hr1 : p.eval (L[i.val]'hi1) = 0 := by
      have hm := Multiset.mem_toFinset.mp (hL_mem_S ⟨i.val, hi1⟩)
      exact (Polynomial.mem_roots hp).mp (Multiset.mem_filter.mp hm).1
    have hr2 : p.eval (L[i.val + 1]'hi2) = 0 := by
      have hm := Multiset.mem_toFinset.mp (hL_mem_S ⟨i.val + 1, hi2⟩)
      exact (Polynomial.mem_roots hp).mp (Multiset.mem_filter.mp hm).1
    obtain ⟨c, hc_mem, hc_der⟩ :=
      exists_hasDerivAt_eq_zero hlt (p.continuous.continuousOn) (hr1.trans hr2.symm)
        (fun x _ => poly_hasDerivAt p x)
    exact ⟨c, hc_mem.1, hc_mem.2, hc_der⟩
  choose c hc_gt hc_lt hc_root using hrolle
  let R : Finset ℝ := Finset.univ.image c
  have hc_inj : Function.Injective c := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : c i < L[i.val + 1]'(by omega) := hc_lt i
      have h2 : L[j.val]'(by omega) < c j := hc_gt j
      have h3 : L[i.val + 1]'(by omega) ≤ L[j.val]'(by omega) := by
        by_cases heq : i.val + 1 = j.val
        · simp [heq]
        · exact le_of_lt (hL_lt ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩ (by simp; omega))
      linarith
    · have h1 : c j < L[j.val + 1]'(by omega) := hc_lt j
      have h2 : L[i.val]'(by omega) < c i := hc_gt i
      have h3 : L[j.val + 1]'(by omega) ≤ L[i.val]'(by omega) := by
        by_cases heq : j.val + 1 = i.val
        · simp [heq]
        · exact le_of_lt (hL_lt ⟨j.val + 1, by omega⟩ ⟨i.val, by omega⟩ (by simp; omega))
      linarith
  have hR_card : R.card = S.card - 1 := by
    rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro x hxS hxR
    rcases Finset.mem_image.mp hxR with ⟨i, _, rfl⟩
    have hxL : c i ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hxS
    obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem hxL
    by_cases hki : k ≤ i.val
    · have hle : L[k]'hk ≤ L[i.val]'(by omega) := by
        by_cases heq : k = i.val
        · simp [heq]
        · exact le_of_lt (hL_lt ⟨k, hk⟩ ⟨i.val, by omega⟩ (by simp; omega))
      linarith [hc_gt i]
    · have hge : L[i.val + 1]'(by omega) ≤ L[k]'hk := by
        by_cases heq : i.val + 1 = k
        · simp [heq]
        · exact le_of_lt (hL_lt ⟨i.val + 1, by omega⟩ ⟨k, hk⟩ (by simp; omega))
      linarith [hc_lt i]
  let D : Finset ℝ := ((Polynomial.derivative p).roots.filter (fun r => 0 < r)).toFinset
  have hderiv_sum : posRootCount (Polynomial.derivative p) = ∑ r ∈ D, (Polynomial.derivative p).rootMultiplicity r := by
    unfold posRootCount
    rw [← Multiset.toFinset_sum_count_eq]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_pos : 0 < r := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hr)).2
    rw [Multiset.count_filter_of_pos hr_pos, Polynomial.count_roots]
  have hR_sub : R ⊆ D := by
    intro x hxR
    rcases Finset.mem_image.mp hxR with ⟨i, _, rfl⟩
    have hLi_pos : 0 < L[i.val]'(by omega) :=
      (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp (hL_mem_S ⟨i.val, by omega⟩))).2
    have hci_pos : 0 < c i := lt_trans hLi_pos (hc_gt i)
    have hci_mem : c i ∈ (Polynomial.derivative p).roots := (Polynomial.mem_roots hdp).mpr (hc_root i)
    exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hci_mem, hci_pos⟩)
  have hS_sub_count : ∑ r ∈ S, (p.rootMultiplicity r - 1) ≤
      ∑ r ∈ S ∩ D, (Polynomial.derivative p).rootMultiplicity r := by
    have hstep1 : ∑ r ∈ S, (p.rootMultiplicity r - 1) ≤
        ∑ r ∈ S, (Polynomial.derivative p).rootMultiplicity r :=
      Finset.sum_le_sum fun r _ => rootMultiplicity_sub_one_le_deriv p hdp r
    have hstep2 : ∑ r ∈ S, (Polynomial.derivative p).rootMultiplicity r =
        ∑ r ∈ S ∩ D, (Polynomial.derivative p).rootMultiplicity r := by
      refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
      intro r hrS hrnot
      have hrD : r ∉ D := fun h => hrnot (Finset.mem_inter.mpr ⟨hrS, h⟩)
      have hr_pos : 0 < r := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hrS)).2
      have hnot_root : r ∉ (Polynomial.derivative p).roots := fun hmem =>
        hrD (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hmem, hr_pos⟩))
      rw [← Polynomial.count_roots, Multiset.count_eq_zero.mpr hnot_root]
    omega
  have hR_count : R.card ≤ ∑ r ∈ R, (Polynomial.derivative p).rootMultiplicity r := by
    have h1 : ∀ r ∈ R, 1 ≤ (Polynomial.derivative p).rootMultiplicity r := by
      intro r hrR
      have hrD : r ∈ D := hR_sub hrR
      have hmem : r ∈ (Polynomial.derivative p).roots := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hrD)).1
      rw [← Polynomial.count_roots]
      exact Multiset.count_pos.mpr hmem
    calc
      R.card = ∑ _r ∈ R, 1 := by simp
      _ ≤ ∑ r ∈ R, (Polynomial.derivative p).rootMultiplicity r := Finset.sum_le_sum h1
  have hdisj_inter : Disjoint (S ∩ D) R := Disjoint.mono_left Finset.inter_subset_left hdisj
  have hunion_sub : (S ∩ D) ∪ R ⊆ D := Finset.union_subset Finset.inter_subset_right hR_sub
  have htot_deriv : (∑ r ∈ S ∩ D, (Polynomial.derivative p).rootMultiplicity r) +
      (∑ r ∈ R, (Polynomial.derivative p).rootMultiplicity r) ≤ posRootCount (Polynomial.derivative p) := by
    rw [← Finset.sum_union hdisj_inter, hderiv_sum]
    exact Finset.sum_le_sum_of_subset hunion_sub
  have hsub_id : (∑ r ∈ S, (p.rootMultiplicity r - 1)) + S.card = ∑ r ∈ S, p.rootMultiplicity r := by
    have hge1 : ∀ r ∈ S, 1 ≤ p.rootMultiplicity r := by
      intro r hrS
      have hmem : r ∈ p.roots := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hrS)).1
      rw [← Polynomial.count_roots]
      exact Multiset.count_pos.mpr hmem
    calc
      (∑ r ∈ S, (p.rootMultiplicity r - 1)) + S.card
          = (∑ r ∈ S, (p.rootMultiplicity r - 1)) + (∑ _r ∈ S, 1) := by simp
      _ = ∑ r ∈ S, (p.rootMultiplicity r - 1 + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ r ∈ S, p.rootMultiplicity r := Finset.sum_congr rfl fun r hr => Nat.sub_add_cancel (hge1 r hr)
  omega

private lemma exists_large_same_sign_leadingCoeff (p : ℝ[X]) (hp : p ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ 0 < p.leadingCoeff * p.eval M := by
  let a : ℝ := p.leadingCoeff
  have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  by_cases hd0 : p.natDegree = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    have hpeq : p = Polynomial.C a := by
      have h0 := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have ha0 : a = p.coeff 0 := by rw [← hd0]; rfl
      rwa [ha0]
    rw [hpeq, Polynomial.leadingCoeff_C, Polynomial.eval_C]
    exact mul_self_pos.mpr ha
  have hd : 1 ≤ p.natDegree := Nat.pos_of_ne_zero hd0
  let d : ℕ := p.natDegree
  let B : ℝ := ∑ k ∈ Finset.range d, |p.coeff k|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let M : ℝ := max 1 (B / |a| + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hBM : B < |a| * M := by
    have h1 : B / |a| + 1 ≤ M := le_max_right _ _
    have h2 : B / |a| < M := by linarith
    have h3 := (div_lt_iff₀ ha_pos).mp h2
    linarith
  have heval : p.eval M = a * M ^ d + ∑ k ∈ Finset.range d, p.coeff k * M ^ k := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  have htail_le : |∑ k ∈ Finset.range d, p.coeff k * M ^ k| ≤ B * M ^ (d - 1) := by
    calc
      |∑ k ∈ Finset.range d, p.coeff k * M ^ k|
          ≤ ∑ k ∈ Finset.range d, |p.coeff k * M ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range d, |p.coeff k| * M ^ k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [abs_mul, abs_pow, abs_of_pos hM_pos]
      _ ≤ ∑ k ∈ Finset.range d, |p.coeff k| * M ^ (d - 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkd : k ≤ d - 1 := by
              have := Finset.mem_range.mp hk
              omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 hkd) (abs_nonneg _)
      _ = B * M ^ (d - 1) := by rw [← Finset.sum_mul]
  have hpow_pos : 0 < M ^ (d - 1) := pow_pos hM_pos (d - 1)
  have htail_lt : |∑ k ∈ Finset.range d, p.coeff k * M ^ k| < |a| * M ^ d := by
    have hpow_eq : M ^ d = M * M ^ (d - 1) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    calc
      |∑ k ∈ Finset.range d, p.coeff k * M ^ k| ≤ B * M ^ (d - 1) := htail_le
      _ < (|a| * M) * M ^ (d - 1) := mul_lt_mul_of_pos_right hBM hpow_pos
      _ = |a| * M ^ d := by rw [hpow_eq]; ring
  refine ⟨M, hM_pos, ?_⟩
  rw [heval]
  set T : ℝ := ∑ k ∈ Finset.range d, p.coeff k * M ^ k
  have hT_bounds := abs_lt.mp htail_lt
  have hMd_pos : 0 < M ^ d := pow_pos hM_pos d
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos'
  · rw [abs_of_neg ha_neg] at hT_bounds
    nlinarith
  · rw [abs_of_pos ha_pos'] at hT_bounds
    nlinarith

/-- **Parity of Positive Real Roots**:
    For every `p : ℝ[X]` with `p.coeff 0 ≠ 0`,
    `posRootCount p % 2 = if p.coeff 0 * p.leadingCoeff < 0 then 1 else 0`. -/
theorem posRootCount_parity :
    ∀ (n : ℕ) (p : ℝ[X]), p.natDegree = n → p.coeff 0 ≠ 0 →
      posRootCount p % 2 = if p.coeff 0 * p.leadingCoeff < 0 then 1 else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hdeg hc0
    have hp : p ≠ 0 := fun h => hc0 (by simp [h])
    by_cases hhas : ∃ r : ℝ, 0 < r ∧ p.IsRoot r
    · obtain ⟨r, hr_pos, hr_root⟩ := hhas
      obtain ⟨q, hq_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hr_root
      have hq_ne : q ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hq_eq; exact hp hq_eq
      have hX_monic : (Polynomial.X - Polynomial.C r).Monic := Polynomial.monic_X_sub_C r
      have hq_deg : q.natDegree < n := by
        have h1 : p.natDegree = (Polynomial.X - Polynomial.C r).natDegree + q.natDegree := by
          rw [hq_eq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq_ne]
        rw [Polynomial.natDegree_X_sub_C] at h1
        omega
      have hlc : p.leadingCoeff = q.leadingCoeff := by
        rw [hq_eq, Polynomial.leadingCoeff_mul, hX_monic.leadingCoeff, one_mul]
      have hc0_rel : p.coeff 0 = (-r) * q.coeff 0 := by
        have h0 := congrArg (fun f : ℝ[X] => f.eval 0) hq_eq
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          zero_sub] at h0
        simpa [Polynomial.coeff_zero_eq_eval_zero] using h0
      have hqc0 : q.coeff 0 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hc0_rel; exact hc0 hc0_rel
      have hcount : posRootCount p = posRootCount q + 1 := by
        unfold posRootCount
        have hroots : p.roots = r ::ₘ q.roots := by
          rw [hq_eq, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero r) hq_ne),
            Polynomial.roots_X_sub_C]
          simp
        rw [hroots, Multiset.filter_cons_of_pos _ hr_pos, Multiset.card_cons]
      have hih := ih q.natDegree hq_deg q rfl hqc0
      rw [hcount, hc0_rel, hlc]
      have hprod : (-r) * q.coeff 0 * q.leadingCoeff = (-r) * (q.coeff 0 * q.leadingCoeff) := by ring
      rw [hprod]
      have hqprod_ne : q.coeff 0 * q.leadingCoeff ≠ 0 :=
        mul_ne_zero hqc0 (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)
      rcases lt_or_gt_of_ne hqprod_ne with hneg | hpos
      · have h1 : ¬ ((-r) * (q.coeff 0 * q.leadingCoeff) < 0) := by nlinarith
        simp only [hneg, h1, ↓reduceIte] at hih ⊢
        omega
      · have h1 : (-r) * (q.coeff 0 * q.leadingCoeff) < 0 := by nlinarith
        have h2 : ¬ (q.coeff 0 * q.leadingCoeff < 0) := not_lt.mpr (le_of_lt hpos)
        simp only [h1, h2, ↓reduceIte] at hih ⊢
        omega
    · -- No positive root: posRootCount p = 0 and p.coeff 0 * p.leadingCoeff > 0 by IVT!
      have hzero : posRootCount p = 0 := by
        unfold posRootCount
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro r hr hrpos
        exact hhas ⟨r, hrpos, (Polynomial.mem_roots hp).mp hr⟩
      rw [hzero]
      have hpos : 0 < p.coeff 0 * p.leadingCoeff := by
        by_contra hle
        have hprod_ne : p.coeff 0 * p.leadingCoeff ≠ 0 :=
          mul_ne_zero hc0 (Polynomial.leadingCoeff_ne_zero.mpr hp)
        have hneg : p.coeff 0 * p.leadingCoeff < 0 := lt_of_le_of_ne (not_lt.mp hle) hprod_ne
        obtain ⟨M, hM_pos, hM_same⟩ := exists_large_same_sign_leadingCoeff p hp
        have h0_eval : p.eval 0 = p.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero p).symm
        have hex_root : ∃ r ∈ Set.Icc (0 : ℝ) M, p.eval r = 0 := by
          rcases lt_or_gt_of_ne hc0 with h0_neg | h0_pos
          · have hlc_pos : 0 < p.leadingCoeff := by nlinarith
            have hM_p : 0 < p.eval M := by nlinarith
            have hmem : (0 : ℝ) ∈ Set.Icc (p.eval 0) (p.eval M) := ⟨by linarith, le_of_lt hM_p⟩
            exact intermediate_value_Icc (le_of_lt hM_pos) p.continuous.continuousOn hmem
          · have hlc_neg : p.leadingCoeff < 0 := by nlinarith
            have hM_n : p.eval M < 0 := by nlinarith
            have hmem : (0 : ℝ) ∈ Set.Icc (p.eval M) (p.eval 0) := ⟨le_of_lt hM_n, by linarith⟩
            exact intermediate_value_Icc' (le_of_lt hM_pos) p.continuous.continuousOn hmem
        obtain ⟨r, ⟨hr0, _⟩, hr_ev⟩ := hex_root
        have hr_ne0 : r ≠ 0 := by
          intro h0; subst h0; rw [h0_eval] at hr_ev; exact hc0 hr_ev
        have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_ne0)
        exact hhas ⟨r, hr_pos, hr_ev⟩
      have hnot : ¬ (p.coeff 0 * p.leadingCoeff < 0) := not_lt.mpr (le_of_lt hpos)
      simp [hnot]

private lemma nonzeroCoeffs_head_last (p : ℝ[X]) (hc0 : p.coeff 0 ≠ 0) :
    (∀ x ∈ nonzeroCoeffs p, x ≠ 0) ∧
    (nonzeroCoeffs p).head? = some (p.coeff 0) ∧
    (nonzeroCoeffs p).getLast? = some p.leadingCoeff := by
  have hp : p ≠ 0 := fun h => hc0 (by simp [h])
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    unfold nonzeroCoeffs at hx
    have h := (List.mem_filter.mp hx).2
    simpa using h
  · unfold nonzeroCoeffs
    rw [List.range_succ_eq_map, List.map_cons, List.filter_cons]
    simp [hc0]
  · unfold nonzeroCoeffs
    rw [List.range_succ, List.map_append, List.map_singleton, List.filter_append, List.filter_cons,
      List.filter_nil]
    have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    simp only [hlc, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ [])]
    rfl

private lemma descartes_aux :
    ∀ (n : ℕ) (p : ℝ[X]), p.natDegree = n →
      posRootCount p ≤ polySignChanges p ∧ 2 ∣ (polySignChanges p - posRootCount p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hdeg
    by_cases hp : p = 0
    · subst hp; simp [posRootCount, polySignChanges, nonzeroCoeffs, signChanges]
    by_cases hc0 : p.coeff 0 = 0
    · -- Factor out X: p = X * q
      have hroot0 : p.IsRoot 0 := by
        rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero]
        exact hc0
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot0
      simp only [Polynomial.C_0, sub_zero] at hq
      have hq_ne : q ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hq; exact hp hq
      have hq_deg : q.natDegree < n := by
        have h1 : p.natDegree = q.natDegree + 1 := by
          rw [hq, Polynomial.natDegree_X_mul hq_ne]
        omega
      have hsc_eq : polySignChanges p = polySignChanges q := by
        unfold polySignChanges
        rw [hq, nonzeroCoeffs_mul_X]
      have hrc_eq : posRootCount p = posRootCount q := by
        unfold posRootCount
        have hroots : p.roots = 0 ::ₘ q.roots := by
          rw [hq, Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero hq_ne), Polynomial.roots_X]
          simp
        rw [hroots, Multiset.filter_cons_of_neg _ (lt_irrefl 0)]
      rw [hsc_eq, hrc_eq]
      exact ih q.natDegree hq_deg q rfl
    · -- p.coeff 0 ≠ 0
      obtain ⟨hnz, hhead, hlast⟩ := nonzeroCoeffs_head_last p hc0
      have hpar_sc : polySignChanges p % 2 = if p.coeff 0 * p.leadingCoeff < 0 then 1 else 0 :=
        signChanges_parity (nonzeroCoeffs p) (p.coeff 0) p.leadingCoeff hnz hhead hlast
      have hpar_rc : posRootCount p % 2 = if p.coeff 0 * p.leadingCoeff < 0 then 1 else 0 :=
        posRootCount_parity n p hdeg hc0
      have hpar : posRootCount p % 2 = polySignChanges p % 2 := hpar_rc.trans hpar_sc.symm
      by_cases hdeg0 : p.natDegree = 0
      · have hroots : p.roots = 0 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
          exact Polynomial.roots_C _
        have hrc0 : posRootCount p = 0 := by simp [posRootCount, hroots]
        have hsc0 : polySignChanges p = 0 := by
          unfold polySignChanges nonzeroCoeffs
          rw [hdeg0]
          simp [signChanges, hc0]
        rw [hrc0, hsc0]
        exact ⟨le_rfl, dvd_zero 2⟩
      · have hdeg_pos : 0 < p.natDegree := Nat.pos_of_ne_zero hdeg0
        have hdp_deg : (Polynomial.derivative p).natDegree < n := by
          have := Polynomial.natDegree_derivative_le (p := p)
          omega
        obtain ⟨ih_le, _⟩ := ih (Polynomial.derivative p).natDegree hdp_deg (Polynomial.derivative p) rfl
        have hrolle := posRootCount_le_derivative_succ p hp
        have hsc_le := polySignChanges_derivative_le p hc0 hdeg_pos
        have hle_succ : posRootCount p ≤ polySignChanges p + 1 := by omega
        have hle : posRootCount p ≤ polySignChanges p := by omega
        refine ⟨hle, ?_⟩
        omega

/-- **Descartes' Rule of Signs (1637)** (proved 100% from scratch):
    For EVERY real polynomial `p : ℝ[X]`:
    1. The number of positive real roots of `p` (counted with multiplicity) is at most the number
       of sign variations of the nonzero coefficients of `p`:
       `posRootCount p ≤ polySignChanges p`.
    2. The difference `polySignChanges p - posRootCount p` is always an EVEN nonnegative integer! -/
theorem descartes_rule_of_signs (p : ℝ[X]) :
    posRootCount p ≤ polySignChanges p ∧ 2 ∣ (polySignChanges p - posRootCount p) :=
  descartes_aux p.natDegree p rfl

/-- **Descartes' Rule of Signs for Negative Real Roots**:
    The number of negative real roots of `p` (counted with multiplicity) equals
    `posRootCount (p.comp (-Polynomial.X))`, hence is at most `polySignChanges (p.comp (-Polynomial.X))`
    and differs from it by an even integer. -/
theorem descartes_rule_of_signs_negative (p : ℝ[X]) :
    (p.roots.filter (fun r => r < 0)).card ≤ polySignChanges (p.comp (-Polynomial.X)) ∧
    2 ∣ (polySignChanges (p.comp (-Polynomial.X)) - (p.roots.filter (fun r => r < 0)).card) := by
  have hneg : (p.roots.filter (fun r => r < 0)).card = posRootCount (p.comp (-Polynomial.X)) := by
    by_cases hp : p = 0
    · subst hp; simp [posRootCount]
    have hcomp_ne : p.comp (-Polynomial.X) ≠ 0 := by
      intro h0
      have h1 : (p.comp (-Polynomial.X)).comp (-Polynomial.X) = 0 := by rw [h0, Polynomial.zero_comp]
      rw [Polynomial.comp_assoc] at h1
      have hnegX : (-Polynomial.X : ℝ[X]).comp (-Polynomial.X) = Polynomial.X := by simp
      rw [hnegX, Polynomial.comp_X] at h1
      exact hp h1
    have hroots_map : (p.comp (-Polynomial.X)).roots = p.roots.map (fun r => -r) := by
      refine Multiset.ext.mpr fun r => ?_
      rw [Polynomial.count_roots]
      have hcount_map : Multiset.count r (p.roots.map (fun x => -x)) = Multiset.count (-r) p.roots := by
        have hinj : Function.Injective (fun x : ℝ => -x) := neg_injective
        conv_lhs => rw [← neg_neg r]
        exact Multiset.count_map_eq_count' (fun x : ℝ => -x) p.roots hinj (-r)
      rw [hcount_map, Polynomial.count_roots]
      -- rootMultiplicity r (p.comp (-X)) = rootMultiplicity (-r) p via involution comp (-X)
      have hcomp_dvd : ∀ (q : ℝ[X]) (k : ℕ) (a : ℝ),
          (Polynomial.X - Polynomial.C a) ^ k ∣ q →
          (Polynomial.X - Polynomial.C (-a)) ^ k ∣ q.comp (-Polynomial.X) := by
        intro q k a ⟨u, hu⟩
        refine ⟨(-1 : ℝ[X]) ^ k * u.comp (-Polynomial.X), ?_⟩
        have hlin : (Polynomial.X - Polynomial.C a).comp (-Polynomial.X) =
            (-1 : ℝ[X]) * (Polynomial.X - Polynomial.C (-a)) := by
          simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_neg]
          ring
        calc
          q.comp (-Polynomial.X)
              = ((Polynomial.X - Polynomial.C a) ^ k * u).comp (-Polynomial.X) := by rw [hu]
          _ = ((Polynomial.X - Polynomial.C a).comp (-Polynomial.X)) ^ k * u.comp (-Polynomial.X) := by
                rw [Polynomial.mul_comp, Polynomial.pow_comp]
          _ = ((-1 : ℝ[X]) * (Polynomial.X - Polynomial.C (-a))) ^ k * u.comp (-Polynomial.X) := by
                rw [hlin]
          _ = (Polynomial.X - Polynomial.C (-a)) ^ k * ((-1 : ℝ[X]) ^ k * u.comp (-Polynomial.X)) := by
                rw [mul_pow]; ring
      refine le_antisymm ?_ ?_
      · refine (Polynomial.le_rootMultiplicity_iff hp).mpr ?_
        have hd := Polynomial.pow_rootMultiplicity_dvd (p.comp (-Polynomial.X)) r
        have hd' := hcomp_dvd (p.comp (-Polynomial.X)) ((p.comp (-Polynomial.X)).rootMultiplicity r) r hd
        rw [Polynomial.comp_assoc] at hd'
        have hnegX : (-Polynomial.X : ℝ[X]).comp (-Polynomial.X) = Polynomial.X := by simp
        rwa [hnegX, Polynomial.comp_X] at hd'
      · refine (Polynomial.le_rootMultiplicity_iff hcomp_ne).mpr ?_
        have hd := Polynomial.pow_rootMultiplicity_dvd p (-r)
        have hd' := hcomp_dvd p (p.rootMultiplicity (-r)) (-r) hd
        rwa [neg_neg] at hd'
    unfold posRootCount
    rw [hroots_map, Multiset.filter_map, Multiset.card_map]
    congr 1
    refine Multiset.filter_congr fun x _ => ?_
    exact ⟨fun h => neg_pos.mpr h, fun h => neg_pos.mp h⟩
  rw [hneg]
  exact descartes_rule_of_signs (p.comp (-Polynomial.X))

end
end DescartesRuleOfSigns
