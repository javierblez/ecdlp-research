import Mathlib

/-!
# Sturm's Exact Real Root Counting Theorem (1829)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `signChanges_skip_between_opp`: Key local sign-variation invariance — inserting ANY real number
   `β` between two nonzero reals `α, γ` of opposite signs (`α * γ < 0`) leaves `signChanges`
   invariant: `signChanges (α :: β :: γ :: rest) = signChanges (α :: γ :: rest)` (for `β ≠ 0`)
   and `signChanges (α :: γ :: rest) = 1 + signChanges (γ :: rest)`.
2. `sturm_local_no_root_const`: On any closed interval `[u, v]` containing no root of any polynomial
   in `S`, the Sturm sign-variation count `sturmVar S u = sturmVar S v`.
3. `sturm_local_single_crit`: Crossing an isolated critical point `r ∈ (u, v)` of a Sturm sequence
   `S` on `[u, v]` preserves `sturmVar` when `S[0](r) ≠ 0` and decreases `sturmVar` by EXACTLY `1`
   when `S[0](r) = 0`.
4. `sturm_exact_root_count`: **Sturm's Exact Real Root Counting Theorem (1829)** — for EVERY Sturm
   sequence `S` on `[a, b]` (`a < b`) with `S[0](a) ≠ 0` and `S[0](b) ≠ 0`, the exact number of
   distinct real roots of `S[0]` in `(a, b)` equals `sturmVar S a - sturmVar S b`!
-/

namespace SturmRealRoots

open Polynomial Finset Filter Topology
open scoped Classical

noncomputable section

/-- Number of sign changes in a list of real numbers. -/
def signChanges : List ℝ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a * b < 0 then 1 else 0) + signChanges (b :: rest)

/-- Sturm sign-variation count `V(x)` of a polynomial list `S` evaluated at `x` (dropping zeros). -/
def sturmVar (S : List ℝ[X]) (x : ℝ) : ℕ :=
  signChanges ((S.map fun q => q.eval x).filter fun v => decide (v ≠ 0))

/-- Standard Sturm sequence axioms for a polynomial list `S` of length `≥ 2` on `[a, b]`. -/
structure IsSturmSeq (S : List ℝ[X]) (a b : ℝ) : Prop where
  hlen : 2 ≤ S.length
  hne_zero : ∀ q ∈ S, q ≠ 0
  hlast_ne : ∀ x ∈ Set.Icc a b, (S[S.length - 1]'(by omega)).eval x ≠ 0
  hmid : ∀ (k : ℕ) (hk1 : 0 < k) (hk2 : k + 1 < S.length) (x : ℝ), x ∈ Set.Icc a b →
    (S[k]'(by omega)).eval x = 0 →
      (S[k - 1]'(by omega)).eval x * (S[k + 1]'hk2).eval x < 0
  hhead : ∀ x ∈ Set.Ioo a b, (S[0]'(by omega)).eval x = 0 →
    0 < (Polynomial.derivative (S[0]'(by omega))).eval x * (S[1]'(by omega)).eval x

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

/-- Same-sign relation for real lists: pairwise strictly positive product. -/
private def SameSign : List ℝ → List ℝ → Prop
  | [], [] => True
  | a :: as, b :: bs => 0 < a * b ∧ SameSign as bs
  | _, _ => False

private lemma signChanges_of_sameSign :
    ∀ (l₁ l₂ : List ℝ), SameSign l₁ l₂ → signChanges l₁ = signChanges l₂ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ h; cases l₂ with | nil => rfl | cons _ _ => exact h.elim
  | cons a as ih =>
    intro l₂ h
    cases l₂ with
    | nil => exact h.elim
    | cons b bs =>
      rcases h with ⟨hab, htail⟩
      cases as with
      | nil => cases bs with | nil => rfl | cons _ _ => exact htail.elim
      | cons a₂ as₂ =>
        cases bs with
        | nil => exact htail.elim
        | cons b₂ bs₂ =>
          rcases htail with ⟨ha2b2, hrest⟩
          have hih := ih (b₂ :: bs₂) ⟨ha2b2, hrest⟩
          simp only [signChanges, hih]
          have hiff : (a * a₂ < 0) ↔ (b * b₂ < 0) := by
            have ha : a ≠ 0 := fun h0 => by rw [h0, zero_mul] at hab; exact lt_irrefl 0 hab
            have hb : b ≠ 0 := fun h0 => by rw [h0, mul_zero] at hab; exact lt_irrefl 0 hab
            have ha2 : a₂ ≠ 0 := fun h0 => by rw [h0, zero_mul] at ha2b2; exact lt_irrefl 0 ha2b2
            have hb2 : b₂ ≠ 0 := fun h0 => by rw [h0, mul_zero] at ha2b2; exact lt_irrefl 0 ha2b2
            rcases lt_or_gt_of_ne ha with h1 | h1 <;>
            rcases lt_or_gt_of_ne hb with h2 | h2 <;>
            rcases lt_or_gt_of_ne ha2 with h3 | h3 <;>
            rcases lt_or_gt_of_ne hb2 with h4 | h4 <;>
            constructor <;> intro _ <;> nlinarith
          simp only [hiff]

/-- Inserting any nonzero real `β` between opposite-sign reals `α, γ` preserves `signChanges`. -/
theorem signChanges_skip_between_opp (α β γ : ℝ) (hβ : β ≠ 0) (hαγ : α * γ < 0) (rest : List ℝ) :
    signChanges (α :: β :: γ :: rest) = signChanges (α :: γ :: rest) := by
  simp only [signChanges, hαγ, ↓reduceIte]
  have hα : α ≠ 0 := fun h0 => by rw [h0, zero_mul] at hαγ; exact lt_irrefl 0 hαγ
  have hγ : γ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hαγ; exact lt_irrefl 0 hαγ
  rcases lt_or_gt_of_ne hα with h1 | h1 <;>
  rcases lt_or_gt_of_ne hβ with h2 | h2 <;>
  rcases lt_or_gt_of_ne hγ with h3 | h3
  · nlinarith
  · have ha : ¬ (α * β < 0) := by nlinarith
    have hb : β * γ < 0 := by nlinarith
    simp [ha, hb]
  · nlinarith
  · have ha : α * β < 0 := by nlinarith
    have hb : ¬ (β * γ < 0) := by nlinarith
    simp [ha, hb]
  · have ha : α * β < 0 := by nlinarith
    have hb : ¬ (β * γ < 0) := by nlinarith
    simp [ha, hb]
  · nlinarith
  · have ha : ¬ (α * β < 0) := by nlinarith
    have hb : β * γ < 0 := by nlinarith
    simp [ha, hb]
  · nlinarith

private lemma poly_same_sign_of_no_root (q : ℝ[X]) {u v : ℝ} (huv : u ≤ v)
    (hno : ∀ x ∈ Set.Icc u v, q.eval x ≠ 0) :
    0 < q.eval u * q.eval v := by
  have hu : q.eval u ≠ 0 := hno u ⟨le_rfl, huv⟩
  have hv : q.eval v ≠ 0 := hno v ⟨huv, le_rfl⟩
  by_contra hle
  have hneg : q.eval u * q.eval v < 0 := lt_of_le_of_ne (not_lt.mp hle) (mul_ne_zero hu hv)
  rcases lt_or_gt_of_ne hu with hu_neg | hu_pos
  · have hv_pos : 0 < q.eval v := by nlinarith
    obtain ⟨r, hr, hrev⟩ := intermediate_value_Icc huv q.continuous.continuousOn ⟨le_of_lt hu_neg, le_of_lt hv_pos⟩
    exact hno r hr hrev
  · have hv_neg : q.eval v < 0 := by nlinarith
    obtain ⟨r, hr, hrev⟩ := intermediate_value_Icc' huv q.continuous.continuousOn ⟨le_of_lt hv_neg, le_of_lt hu_pos⟩
    exact hno r hr hrev

/-- **No-root invariance**: if no polynomial in `S` vanishes on `[u, v]`, `sturmVar S u = sturmVar S v`. -/
theorem sturm_local_no_root_const (S : List ℝ[X]) {u v : ℝ} (huv : u ≤ v)
    (hno : ∀ q ∈ S, ∀ x ∈ Set.Icc u v, q.eval x ≠ 0) :
    sturmVar S u = sturmVar S v := by
  unfold sturmVar
  refine signChanges_of_sameSign _ _ ?_
  induction S with
  | nil => trivial
  | cons q qs ih =>
    have hq_u : q.eval u ≠ 0 := hno q List.mem_cons_self u ⟨le_rfl, huv⟩
    have hq_v : q.eval v ≠ 0 := hno q List.mem_cons_self v ⟨huv, le_rfl⟩
    simp only [List.map_cons, List.filter_cons, hq_u, hq_v, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    exact ⟨poly_same_sign_of_no_root q huv (hno q List.mem_cons_self),
      ih fun q' hq' => hno q' (List.mem_cons_of_mem q hq')⟩

/-- Key list reduction: dropping internal zero-at-`r` entries whose neighbors have opposite signs at
    `x` preserves `signChanges` of the evaluated list at `x` (when all entries are nonzero at `x`). -/
private lemma signChanges_filter_nonzero_at_r :
    ∀ (l : List ℝ[X]) (r x : ℝ),
      (∀ q ∈ l, q.eval x ≠ 0) →
      (∀ (q : ℝ[X]), l.head? = some q → q.eval r ≠ 0) →
      (∀ (q : ℝ[X]), l.getLast? = some q → q.eval r ≠ 0) →
      (∀ (k : ℕ) (hk1 : 0 < k) (hk2 : k + 1 < l.length),
        (l[k]'(by omega)).eval r = 0 →
          (l[k - 1]'(by omega)).eval x * (l[k + 1]'hk2).eval x < 0 ∧
          (l[k - 1]'(by omega)).eval r ≠ 0 ∧ (l[k + 1]'hk2).eval r ≠ 0) →
      signChanges (l.map fun q => q.eval x) =
        signChanges ((l.filter fun q => decide (q.eval r ≠ 0)).map fun q => q.eval x) := by
  intro l
  have hlen_ind : ∀ (n : ℕ) (l : List ℝ[X]) (r x : ℝ), l.length = n →
      (∀ q ∈ l, q.eval x ≠ 0) →
      (∀ (q : ℝ[X]), l.head? = some q → q.eval r ≠ 0) →
      (∀ (q : ℝ[X]), l.getLast? = some q → q.eval r ≠ 0) →
      (∀ (k : ℕ) (hk1 : 0 < k) (hk2 : k + 1 < l.length),
        (l[k]'(by omega)).eval r = 0 →
          (l[k - 1]'(by omega)).eval x * (l[k + 1]'hk2).eval x < 0 ∧
          (l[k - 1]'(by omega)).eval r ≠ 0 ∧ (l[k + 1]'hk2).eval r ≠ 0) →
      signChanges (l.map fun q => q.eval x) =
        signChanges ((l.filter fun q => decide (q.eval r ≠ 0)).map fun q => q.eval x) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro l r x hlen hnz_x hhead_r hlast_r hmid
      cases l with
      | nil => simp
      | cons p₁ rest₁ =>
        have hp1_r : p₁.eval r ≠ 0 := hhead_r p₁ rfl
        cases rest₁ with
        | nil => simp [hp1_r]
        | cons p₂ rest₂ =>
          by_cases hp2_r : p₂.eval r = 0
          · -- p₂ vanishes at r, so rest₂ must be nonempty (p₂ cannot be the last element!)
            cases rest₂ with
            | nil =>
              have h2 := hlast_r p₂ rfl
              exact (h2 hp2_r).elim
            | cons p₃ rest₃ =>
              have hm1 := hmid 1 (by omega) (by simp) (by simpa using hp2_r)
              have hopp_x : p₁.eval x * p₃.eval x < 0 := by simpa using hm1.1
              have hp3_r : p₃.eval r ≠ 0 := by simpa using hm1.2.2
              have hp2_x : p₂.eval x ≠ 0 := hnz_x p₂ (by simp)
              have htail_ih := ih (p₃ :: rest₃).length (by rw [← hlen]; simp) (p₃ :: rest₃) r x rfl
                (fun q hq => hnz_x q (by simp [hq]))
                (fun q hq => by simp at hq; subst hq; exact hp3_r)
                (fun q hq => hlast_r q (by simpa using hq))
                (fun k hk1 hk2 hzk => by
                  cases k with
                  | zero => omega
                  | succ k' =>
                    have := hmid (k' + 3) (by omega) (by simp at hk2 ⊢; omega) (by simpa using hzk)
                    simpa using this)
              simp only [List.map_cons, List.filter_cons, hp1_r, hp2_r, hp3_r, ne_eq,
                not_false_eq_true, not_true_eq_false, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
              rw [signChanges_skip_between_opp (p₁.eval x) (p₂.eval x) (p₃.eval x) hp2_x hopp_x]
              simp only [signChanges, hopp_x, ↓reduceIte]
              have htail_eq : signChanges ((p₃ :: rest₃).map fun q => q.eval x) =
                  signChanges (((p₃ :: rest₃).filter fun q => decide (q.eval r ≠ 0)).map fun q => q.eval x) := htail_ih
              simp only [List.map_cons, List.filter_cons, hp3_r, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at htail_eq
              rw [htail_eq]
          · -- p₂(r) ≠ 0: strip p₁ and induct on p₂ :: rest₂!
            have htail_ih := ih (p₂ :: rest₂).length (by rw [← hlen]; simp) (p₂ :: rest₂) r x rfl
              (fun q hq => hnz_x q (by simp [hq]))
              (fun q hq => by simp at hq; subst hq; exact hp2_r)
              (fun q hq => hlast_r q (by simpa using hq))
              (fun k hk1 hk2 hzk => by
                cases k with
                | zero => omega
                | succ k' =>
                  have := hmid (k' + 2) (by omega) (by simp at hk2 ⊢; omega) (by simpa using hzk)
                  simpa using this)
            simp only [List.map_cons, List.filter_cons, hp1_r, hp2_r, ne_eq, not_false_eq_true,
              decide_true, ↓reduceIte]
            simp only [List.map_cons, List.filter_cons, hp2_r, ne_eq, not_false_eq_true,
              decide_true, ↓reduceIte] at htail_ih
            simp only [signChanges, htail_ih]
  intro r x h1 h2 h3 h4
  exact hlen_ind l.length l r x rfl h1 h2 h3 h4

/-- **Local Sturm Jump Lemma** (100% from scratch):
    On `[u, v] ⊆ [a, b]` containing a single isolated critical point `r ∈ (u, v)` (no `q ∈ S`
    vanishes on `[u, v] \ {r}`):
    - if `S[0](r) ≠ 0`, `sturmVar S u = sturmVar S v`;
    - if `S[0](r) = 0`, `sturmVar S u = sturmVar S v + 1`. -/
theorem sturm_local_single_crit (S : List ℝ[X]) {a b u v r : ℝ}
    (hS : IsSturmSeq S a b)
    (hau : a ≤ u) (hur : u < r) (hrv : r < v) (hvb : v ≤ b)
    (hiso : ∀ q ∈ S, ∀ x ∈ Set.Icc u v, x ≠ r → q.eval x ≠ 0) :
    sturmVar S u = sturmVar S v + if (S[0]'(by have := hS.hlen; omega)).eval r = 0 then 1 else 0 := by
  have hlen := hS.hlen
  have hru_sub : ∀ x ∈ Set.Icc u v, x ∈ Set.Icc a b := fun x ⟨h1, h2⟩ => ⟨le_trans hau h1, le_trans h2 hvb⟩
  have hr_Ioo : r ∈ Set.Ioo a b := ⟨lt_of_le_of_lt hau hur, lt_of_lt_of_le hrv hvb⟩
  have hr_Icc : r ∈ Set.Icc a b := ⟨le_of_lt hr_Ioo.1, le_of_lt hr_Ioo.2⟩
  have hnz_u : ∀ q ∈ S, q.eval u ≠ 0 := fun q hq => hiso q hq u ⟨le_rfl, le_of_lt (lt_trans hur hrv)⟩ (ne_of_lt hur)
  have hnz_v : ∀ q ∈ S, q.eval v ≠ 0 := fun q hq => hiso q hq v ⟨le_of_lt (lt_trans hur hrv), le_rfl⟩ (ne_of_gt hrv)
  have hsame_of_nz : ∀ q ∈ S, q.eval r ≠ 0 → 0 < q.eval u * q.eval v := by
    intro q hq hqr
    refine poly_same_sign_of_no_root q (le_of_lt (lt_trans hur hrv)) fun x hx => ?_
    by_cases hxr : x = r
    · subst hxr; exact hqr
    · exact hiso q hq x hx hxr
  have hsame_u_r : ∀ q ∈ S, q.eval r ≠ 0 → 0 < q.eval u * q.eval r := by
    intro q hq hqr
    refine poly_same_sign_of_no_root q (le_of_lt hur) fun x ⟨h1, h2⟩ => ?_
    by_cases hxr : x = r
    · subst hxr; exact hqr
    · exact hiso q hq x ⟨h1, le_trans h2 (le_of_lt hrv)⟩ hxr
  have hsame_r_v : ∀ q ∈ S, q.eval r ≠ 0 → 0 < q.eval r * q.eval v := by
    intro q hq hqr
    refine poly_same_sign_of_no_root q (le_of_lt hrv) fun x ⟨h1, h2⟩ => ?_
    by_cases hxr : x = r
    · subst hxr; exact hqr
    · exact hiso q hq x ⟨le_trans (le_of_lt hur) h1, h2⟩ hxr
  -- Helper: given a sublist T whose head and last don't vanish at r, sturmVar T u = sturmVar T v!
  have hsub_inv : ∀ (T : List ℝ[X]),
      (∀ q ∈ T, q ∈ S) →
      (∀ q, T.head? = some q → q.eval r ≠ 0) →
      (∀ q, T.getLast? = some q → q.eval r ≠ 0) →
      (∀ (k : ℕ) (hk1 : 0 < k) (hk2 : k + 1 < T.length),
        (T[k]'(by omega)).eval r = 0 →
          (T[k - 1]'(by omega)).eval r * (T[k + 1]'hk2).eval r < 0) →
      sturmVar T u = sturmVar T v := by
    intro T hTS hTh hTl hTm
    have hTu : (T.map fun q => q.eval u).filter (fun w => decide (w ≠ 0)) = T.map fun q => q.eval u := by
      refine List.filter_eq_self.mpr fun w hw => ?_
      rcases List.mem_map.mp hw with ⟨q, hqT, rfl⟩
      simp [hnz_u q (hTS q hqT)]
    have hTv : (T.map fun q => q.eval v).filter (fun w => decide (w ≠ 0)) = T.map fun q => q.eval v := by
      refine List.filter_eq_self.mpr fun w hw => ?_
      rcases List.mem_map.mp hw with ⟨q, hqT, rfl⟩
      simp [hnz_v q (hTS q hqT)]
    unfold sturmVar
    rw [hTu, hTv]
    have hmid_uv : ∀ (k : ℕ) (hk1 : 0 < k) (hk2 : k + 1 < T.length),
        (T[k]'(by omega)).eval r = 0 →
        ((T[k - 1]'(by omega)).eval u * (T[k + 1]'hk2).eval u < 0 ∧
         (T[k - 1]'(by omega)).eval r ≠ 0 ∧ (T[k + 1]'hk2).eval r ≠ 0) ∧
        ((T[k - 1]'(by omega)).eval v * (T[k + 1]'hk2).eval v < 0 ∧
         (T[k - 1]'(by omega)).eval r ≠ 0 ∧ (T[k + 1]'hk2).eval r ≠ 0) := by
      intro k hk1 hk2 hzk
      have hopp := hTm k hk1 hk2 hzk
      have h1r : (T[k - 1]'(by omega)).eval r ≠ 0 := fun h0 => by rw [h0, zero_mul] at hopp; exact lt_irrefl 0 hopp
      have h2r : (T[k + 1]'hk2).eval r ≠ 0 := fun h0 => by rw [h0, mul_zero] at hopp; exact lt_irrefl 0 hopp
      have h1u := hsame_u_r _ (hTS _ (List.getElem_mem _)) h1r
      have h2u := hsame_u_r _ (hTS _ (List.getElem_mem _)) h2r
      have h1v := hsame_r_v _ (hTS _ (List.getElem_mem _)) h1r
      have h2v := hsame_r_v _ (hTS _ (List.getElem_mem _)) h2r
      have hopp_u : (T[k - 1]'(by omega)).eval u * (T[k + 1]'hk2).eval u < 0 := by
        rcases lt_or_gt_of_ne h1r with h1 | h1 <;> rcases lt_or_gt_of_ne h2r with h2 | h2
        · nlinarith
        · have : (T[k - 1]'(by omega)).eval u < 0 := by nlinarith
          have : 0 < (T[k + 1]'hk2).eval u := by nlinarith
          nlinarith
        · have : 0 < (T[k - 1]'(by omega)).eval u := by nlinarith
          have : (T[k + 1]'hk2).eval u < 0 := by nlinarith
          nlinarith
        · nlinarith
      have hopp_v : (T[k - 1]'(by omega)).eval v * (T[k + 1]'hk2).eval v < 0 := by
        rcases lt_or_gt_of_ne h1r with h1 | h1 <;> rcases lt_or_gt_of_ne h2r with h2 | h2
        · nlinarith
        · have : (T[k - 1]'(by omega)).eval v < 0 := by nlinarith
          have : 0 < (T[k + 1]'hk2).eval v := by nlinarith
          nlinarith
        · have : 0 < (T[k - 1]'(by omega)).eval v := by nlinarith
          have : (T[k + 1]'hk2).eval v < 0 := by nlinarith
          nlinarith
        · nlinarith
      exact ⟨⟨hopp_u, h1r, h2r⟩, ⟨hopp_v, h1r, h2r⟩⟩
    rw [signChanges_filter_nonzero_at_r T r u (fun q hq => hnz_u q (hTS q hq)) hTh hTl
          (fun k hk1 hk2 hz => (hmid_uv k hk1 hk2 hz).1),
        signChanges_filter_nonzero_at_r T r v (fun q hq => hnz_v q (hTS q hq)) hTh hTl
          (fun k hk1 hk2 hz => (hmid_uv k hk1 hk2 hz).2)]
    refine signChanges_of_sameSign _ _ ?_
    have hfilt : ∀ q ∈ T.filter (fun q => decide (q.eval r ≠ 0)), 0 < q.eval u * q.eval v := by
      intro q hq
      have ⟨hqT, hqr⟩ := List.mem_filter.mp hq
      exact hsame_of_nz q (hTS q hqT) (by simpa using hqr)
    have hss : ∀ (L : List ℝ[X]), (∀ q ∈ L, 0 < q.eval u * q.eval v) →
        SameSign (L.map fun q => q.eval u) (L.map fun q => q.eval v) := by
      intro L
      induction L with
      | nil => intro _; trivial
      | cons q qs ih =>
        intro h
        exact ⟨h q List.mem_cons_self, ih fun q' hq' => h q' (List.mem_cons_of_mem q hq')⟩
    exact hss _ hfilt
  have hS_last : ∀ q, S.getLast? = some q → q.eval r ≠ 0 := by
    intro q hq
    have hlen_pos : 0 < S.length := by omega
    have hgl : S.getLast? = some (S[S.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_getElem?]
      simp [List.getElem?_eq_getElem (show S.length - 1 < S.length by omega)]
    rw [hgl, Option.some.injEq] at hq
    subst hq
    exact hS.hlast_ne r hr_Icc
  by_cases h0r : (S[0]'(by omega)).eval r = 0
  · simp only [h0r, ↓reduceIte]
    -- S = p₀ :: p₁ :: rest, with p₀(r) = 0, p₀'(r) * p₁(r) > 0, so p₁(r) ≠ 0!
    match hS_eq : S with
    | [] => simp [hS_eq] at hlen
    | [_] => simp [hS_eq] at hlen
    | p₀ :: p₁ :: rest =>
      have hp0_r : p₀.eval r = 0 := by simpa [hS_eq] using h0r
      have hder_pos : 0 < (Polynomial.derivative p₀).eval r * p₁.eval r := by
        simpa [hS_eq] using hS.hhead r hr_Ioo h0r
      have hp1_r : p₁.eval r ≠ 0 := fun h0 => by rw [h0, mul_zero] at hder_pos; exact lt_irrefl 0 hder_pos
      have hp0'_r : (Polynomial.derivative p₀).eval r ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hder_pos; exact lt_irrefl 0 hder_pos
      -- Local derivative sign of p₀ at r gives p₀(u) * p₁(u) < 0 and p₀(v) * p₁(v) > 0!
      have hp0_left : p₀.eval u * (Polynomial.derivative p₀).eval r < 0 := by
        have hd := (poly_hasDerivAt p₀ r).tendsto_slope_zero.mono_left
          (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Iio (0 : ℝ)) => ne_of_lt ht))
        have hpos_slope : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0),
            0 < (t⁻¹ * (p₀.eval (r + t) - p₀.eval r)) * (Polynomial.derivative p₀).eval r := by
          have hlim : Filter.Tendsto (fun t => (t⁻¹ * (p₀.eval (r + t) - p₀.eval r)) * (Polynomial.derivative p₀).eval r)
              (nhdsWithin 0 (Set.Iio 0)) (nhds ((Polynomial.derivative p₀).eval r * (Polynomial.derivative p₀).eval r)) := by
            have h1 := hd.mul_const ((Polynomial.derivative p₀).eval r)
            simpa [smul_eq_mul] using h1
          exact hlim.eventually (Ioi_mem_nhds (mul_self_pos.mpr hp0'_r))
        have hsmall : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0), u - r < t :=
          eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (by linarith))
        have hne_bot : (nhdsWithin (0 : ℝ) (Set.Iio 0)).NeBot := nhdsWithin_Iio_neBot le_rfl
        obtain ⟨t, ⟨ht_pos, ht_gt⟩, ht_neg⟩ := ((hpos_slope.and hsmall).and self_mem_nhdsWithin).exists
        rw [hp0_r, sub_zero] at ht_pos
        have ht_ne : t ≠ 0 := ne_of_lt ht_neg
        have hpt_neg : p₀.eval (r + t) * (Polynomial.derivative p₀).eval r < 0 := by
          have hmul : t * ((t⁻¹ * p₀.eval (r + t)) * (Polynomial.derivative p₀).eval r) < 0 :=
            mul_neg_of_neg_of_pos ht_neg ht_pos
          have hsimp : t * ((t⁻¹ * p₀.eval (r + t)) * (Polynomial.derivative p₀).eval r) =
              p₀.eval (r + t) * (Polynomial.derivative p₀).eval r := by
            field_simp [ht_ne]
          rwa [hsimp] at hmul
        have hsame_u : 0 < p₀.eval u * p₀.eval (r + t) := by
          refine poly_same_sign_of_no_root p₀ (by linarith) fun x ⟨h1, h2⟩ => ?_
          exact hiso p₀ (by rw [hS_eq]; simp) x ⟨h1, by linarith⟩ (by linarith)
        have hp0_rt_ne : p₀.eval (r + t) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hpt_neg; exact lt_irrefl 0 hpt_neg
        rcases lt_or_gt_of_ne hp0_rt_ne with h1 | h1
        · have : p₀.eval u < 0 := by nlinarith
          have : 0 < (Polynomial.derivative p₀).eval r := by nlinarith
          nlinarith
        · have : 0 < p₀.eval u := by nlinarith
          have : (Polynomial.derivative p₀).eval r < 0 := by nlinarith
          nlinarith
      have hp0_right : 0 < p₀.eval v * (Polynomial.derivative p₀).eval r := by
        have hd := (poly_hasDerivAt p₀ r).tendsto_slope_zero.mono_left
          (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => ne_of_gt ht))
        have hpos_slope : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
            0 < (t⁻¹ * (p₀.eval (r + t) - p₀.eval r)) * (Polynomial.derivative p₀).eval r := by
          have hlim : Filter.Tendsto (fun t => (t⁻¹ * (p₀.eval (r + t) - p₀.eval r)) * (Polynomial.derivative p₀).eval r)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Polynomial.derivative p₀).eval r * (Polynomial.derivative p₀).eval r)) := by
            have h1 := hd.mul_const ((Polynomial.derivative p₀).eval r)
            simpa [smul_eq_mul] using h1
          exact hlim.eventually (Ioi_mem_nhds (mul_self_pos.mpr hp0'_r))
        have hsmall : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < v - r :=
          eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by linarith))
        have hne_bot : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
        obtain ⟨t, ⟨ht_pos, ht_lt⟩, ht_gt0⟩ := ((hpos_slope.and hsmall).and self_mem_nhdsWithin).exists
        rw [hp0_r, sub_zero] at ht_pos
        have ht_ne : t ≠ 0 := ne_of_gt ht_gt0
        have hpt_pos : 0 < p₀.eval (r + t) * (Polynomial.derivative p₀).eval r := by
          have hmul : 0 < t * ((t⁻¹ * p₀.eval (r + t)) * (Polynomial.derivative p₀).eval r) :=
            mul_pos ht_gt0 ht_pos
          have hsimp : t * ((t⁻¹ * p₀.eval (r + t)) * (Polynomial.derivative p₀).eval r) =
              p₀.eval (r + t) * (Polynomial.derivative p₀).eval r := by
            field_simp [ht_ne]
          rwa [hsimp] at hmul
        have hsame_v : 0 < p₀.eval (r + t) * p₀.eval v := by
          refine poly_same_sign_of_no_root p₀ (by linarith) fun x ⟨h1, h2⟩ => ?_
          exact hiso p₀ (by rw [hS_eq]; simp) x ⟨by linarith, h2⟩ (by linarith)
        have hp0_rt_ne : p₀.eval (r + t) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hpt_pos; exact lt_irrefl 0 hpt_pos
        rcases lt_or_gt_of_ne hp0_rt_ne with h1 | h1
        · have : p₀.eval v < 0 := by nlinarith
          have : (Polynomial.derivative p₀).eval r < 0 := by nlinarith
          nlinarith
        · have : 0 < p₀.eval v := by nlinarith
          have : 0 < (Polynomial.derivative p₀).eval r := by nlinarith
          nlinarith
      have hp1_u_r : 0 < p₁.eval u * p₁.eval r := hsame_u_r p₁ (by rw [hS_eq]; simp) hp1_r
      have hp1_r_v : 0 < p₁.eval r * p₁.eval v := hsame_r_v p₁ (by rw [hS_eq]; simp) hp1_r
      have h01_u : p₀.eval u * p₁.eval u < 0 := by
        rcases lt_or_gt_of_ne hp0'_r with h' | h'
        · have h1 : 0 < p₀.eval u := by nlinarith
          have h2 : p₁.eval r < 0 := by nlinarith
          have h3 : p₁.eval u < 0 := by nlinarith
          nlinarith
        · have h1 : p₀.eval u < 0 := by nlinarith
          have h2 : 0 < p₁.eval r := by nlinarith
          have h3 : 0 < p₁.eval u := by nlinarith
          nlinarith
      have h01_v : 0 < p₀.eval v * p₁.eval v := by
        rcases lt_or_gt_of_ne hp0'_r with h' | h'
        · have h1 : p₀.eval v < 0 := by nlinarith
          have h2 : p₁.eval r < 0 := by nlinarith
          have h3 : p₁.eval v < 0 := by nlinarith
          nlinarith
        · have h1 : 0 < p₀.eval v := by nlinarith
          have h2 : 0 < p₁.eval r := by nlinarith
          have h3 : 0 < p₁.eval v := by nlinarith
          nlinarith
      have htail_eq : sturmVar (p₁ :: rest) u = sturmVar (p₁ :: rest) v := by
        refine hsub_inv (p₁ :: rest) (fun q hq => by rw [hS_eq]; simp [hq])
          (fun q hq => by simp at hq; subst hq; exact hp1_r)
          (fun q hq => hS_last q (by rw [hS_eq]; simpa using hq))
          (fun k hk1 hk2 hzk => ?_)
        cases k with
        | zero => omega
        | succ k' =>
          have hm := hS.hmid (k' + 2) (by omega) (by rw [hS_eq]; simp at hk2 ⊢; omega) r hr_Icc
            (by simpa [hS_eq] using hzk)
          simpa [hS_eq] using hm
      have hp0_u : p₀.eval u ≠ 0 := hnz_u p₀ (by rw [hS_eq]; simp)
      have hp1_u : p₁.eval u ≠ 0 := hnz_u p₁ (by rw [hS_eq]; simp)
      have hp0_v : p₀.eval v ≠ 0 := hnz_v p₀ (by rw [hS_eq]; simp)
      have hp1_v : p₁.eval v ≠ 0 := hnz_v p₁ (by rw [hS_eq]; simp)
      have h01_v_not : ¬ (p₀.eval v * p₁.eval v < 0) := not_lt.mpr (le_of_lt h01_v)
      unfold sturmVar at htail_eq ⊢
      simp only [List.map_cons, List.filter_cons, hp0_u, hp1_u, hp0_v, hp1_v, ne_eq,
        not_false_eq_true, decide_true, ↓reduceIte] at htail_eq ⊢
      simp only [signChanges, h01_u, h01_v_not, ↓reduceIte, zero_add]
      omega
  · simp only [h0r, ↓reduceIte, add_zero]
    refine hsub_inv S (fun _ h => h) ?_ hS_last (fun k hk1 hk2 hzk => hS.hmid k hk1 hk2 r hr_Icc hzk)
    intro q hq
    have h0 : S.head? = some (S[0]'(by omega)) := by
      rw [List.head?_eq_getElem?]
      simp [List.getElem?_eq_getElem (show 0 < S.length by omega)]
    rw [h0, Option.some.injEq] at hq
    subst hq
    exact h0r

/-- Endpoint perturbation invariance: if `S[0](r) ≠ 0` at an endpoint `r ∈ [a, b]` and no `q ∈ S`
    vanishes on `(r, x]` (resp. `[x, r)`), then `sturmVar S r = sturmVar S x`. -/
private lemma sturm_endpoint_eq (S : List ℝ[X]) {a b r x : ℝ}
    (hS : IsSturmSeq S a b) (hr_Icc : r ∈ Set.Icc a b) (h0r : (S[0]'(by have := hS.hlen; omega)).eval r ≠ 0)
    (hno_seg : ∀ q ∈ S, ∀ t ∈ Set.Icc (min r x) (max r x), t ≠ r → q.eval t ≠ 0)
    (hxr : x ≠ r) :
    sturmVar S r = sturmVar S x := by
  have hlen := hS.hlen
  have hnz_x : ∀ q ∈ S, q.eval x ≠ 0 := fun q hq =>
    hno_seg q hq x ⟨min_le_right r x, le_max_right r x⟩ hxr
  have hsame : ∀ q ∈ S, q.eval r ≠ 0 → 0 < q.eval x * q.eval r := by
    intro q hq hqr
    have h1 := poly_same_sign_of_no_root q min_le_max fun t ht => by
      by_cases htr : t = r
      · subst htr; exact hqr
      · exact hno_seg q hq t ht htr
    rcases le_total r x with hrx | hxr'
    · rw [min_eq_left hrx, max_eq_right hrx, mul_comm] at h1; exact h1
    · rw [min_eq_right hxr', max_eq_left hxr'] at h1; exact h1
  have hSx : (S.map fun q => q.eval x).filter (fun w => decide (w ≠ 0)) = S.map fun q => q.eval x := by
    refine List.filter_eq_self.mpr fun w hw => ?_
    rcases List.mem_map.mp hw with ⟨q, hqS, rfl⟩
    simp [hnz_x q hqS]
  have hSr : (S.map fun q => q.eval r).filter (fun w => decide (w ≠ 0)) =
      (S.filter fun q => decide (q.eval r ≠ 0)).map fun q => q.eval r := by
    have hmap_filt : ∀ (L : List ℝ[X]),
        (L.map fun q => q.eval r).filter (fun w => decide (w ≠ 0)) =
        (L.filter fun q => decide (q.eval r ≠ 0)).map fun q => q.eval r := by
      intro L
      induction L with
      | nil => simp
      | cons q qs ih =>
        simp only [List.map_cons, List.filter_cons]
        by_cases hqr : q.eval r = 0
        · simp only [hqr, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ih
        · simp only [hqr, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons]
          exact congrArg (q.eval r :: ·) ih
    exact hmap_filt S
  unfold sturmVar
  rw [hSx, hSr]
  have hhead : ∀ q, S.head? = some q → q.eval r ≠ 0 := by
    intro q hq
    have h0 : S.head? = some (S[0]'(by omega)) := by
      rw [List.head?_eq_getElem?]; simp [List.getElem?_eq_getElem (show 0 < S.length by omega)]
    rw [h0, Option.some.injEq] at hq; subst hq; exact h0r
  have hlast : ∀ q, S.getLast? = some q → q.eval r ≠ 0 := by
    intro q hq
    have hgl : S.getLast? = some (S[S.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_getElem?]; simp [List.getElem?_eq_getElem (show S.length - 1 < S.length by omega)]
    rw [hgl, Option.some.injEq] at hq; subst hq; exact hS.hlast_ne r hr_Icc
  have hmid : ∀ (k : ℕ) (hk1 : 0 < k) (hk2 : k + 1 < S.length),
      (S[k]'(by omega)).eval r = 0 →
        (S[k - 1]'(by omega)).eval x * (S[k + 1]'hk2).eval x < 0 ∧
        (S[k - 1]'(by omega)).eval r ≠ 0 ∧ (S[k + 1]'hk2).eval r ≠ 0 := by
    intro k hk1 hk2 hzk
    have hopp := hS.hmid k hk1 hk2 r hr_Icc hzk
    have h1r : (S[k - 1]'(by omega)).eval r ≠ 0 := fun h0 => by rw [h0, zero_mul] at hopp; exact lt_irrefl 0 hopp
    have h2r : (S[k + 1]'hk2).eval r ≠ 0 := fun h0 => by rw [h0, mul_zero] at hopp; exact lt_irrefl 0 hopp
    have h1x := hsame _ (List.getElem_mem _) h1r
    have h2x := hsame _ (List.getElem_mem _) h2r
    refine ⟨?_, h1r, h2r⟩
    rcases lt_or_gt_of_ne h1r with h1 | h1 <;> rcases lt_or_gt_of_ne h2r with h2 | h2
    · nlinarith
    · have : (S[k - 1]'(by omega)).eval x < 0 := by nlinarith
      have : 0 < (S[k + 1]'hk2).eval x := by nlinarith
      nlinarith
    · have : 0 < (S[k - 1]'(by omega)).eval x := by nlinarith
      have : (S[k + 1]'hk2).eval x < 0 := by nlinarith
      nlinarith
    · nlinarith
  rw [signChanges_filter_nonzero_at_r S r x hnz_x hhead hlast hmid]
  refine signChanges_of_sameSign _ _ ?_
  have hfilt : ∀ q ∈ S.filter (fun q => decide (q.eval r ≠ 0)), 0 < q.eval r * q.eval x := by
    intro q hq
    have ⟨hqS, hqr⟩ := List.mem_filter.mp hq
    rw [mul_comm]
    exact hsame q hqS (by simpa using hqr)
  have hss : ∀ (L : List ℝ[X]), (∀ q ∈ L, 0 < q.eval r * q.eval x) →
      SameSign (L.map fun q => q.eval r) (L.map fun q => q.eval x) := by
    intro L
    induction L with
    | nil => intro _; trivial
    | cons q qs ih =>
      intro h
      exact ⟨h q List.mem_cons_self, ih fun q' hq' => h q' (List.mem_cons_of_mem q hq')⟩
  exact hss _ hfilt

/-- **Sturm's Exact Real Root Counting Theorem (1829)** (proved 100% from scratch):
    For any Sturm sequence `S` on `[a, b]` (`a < b`) with `S[0](a) ≠ 0` and `S[0](b) ≠ 0`,
    the exact number of distinct real roots of `S[0]` in `(a, b)` equals
    `sturmVar S a - sturmVar S b` (and `sturmVar S b ≤ sturmVar S a`). -/
theorem sturm_exact_root_count (S : List ℝ[X]) {a b : ℝ} (hab : a < b)
    (hS : IsSturmSeq S a b)
    (ha0 : (S[0]'(by have := hS.hlen; omega)).eval a ≠ 0)
    (hb0 : (S[0]'(by have := hS.hlen; omega)).eval b ≠ 0) :
    let p₀ : ℝ[X] := S[0]'(by have := hS.hlen; omega)
    let rootsIn : Finset ℝ := p₀.roots.toFinset.filter fun r => a < r ∧ r < b
    sturmVar S a = sturmVar S b + rootsIn.card ∧
    rootsIn.card = sturmVar S a - sturmVar S b := by
  intro p₀ rootsIn
  have hlen := hS.hlen
  -- Finite set Z of all roots of all polynomials in S strictly inside (a, b)
  let Z : Finset ℝ := S.toFinset.biUnion fun q => q.roots.toFinset.filter fun r => a < r ∧ r < b
  have hZ_spec : ∀ x : ℝ, a < x → x < b → ((∃ q ∈ S, q.eval x = 0) ↔ x ∈ Z) := by
    intro x hax hxb
    simp only [Z, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter, Multiset.mem_toFinset]
    constructor
    · rintro ⟨q, hqS, hqx⟩
      exact ⟨q, hqS, (Polynomial.mem_roots (hS.hne_zero q hqS)).mpr hqx, hax, hxb⟩
    · rintro ⟨q, hqS, hroot, _, _⟩
      exact ⟨q, hqS, (Polynomial.mem_roots (hS.hne_zero q hqS)).mp hroot⟩
  -- Strong induction over interior subintervals [u, v] ⊆ [a, b] avoiding Z at endpoints!
  have hcore : ∀ (m : ℕ) (u v : ℝ),
      a ≤ u → u < v → v ≤ b →
      (∀ q ∈ S, q.eval u ≠ 0) →
      (∀ q ∈ S, q.eval v ≠ 0) →
      (Z.filter fun r => u < r ∧ r < v).card = m →
      sturmVar S u = sturmVar S v + (p₀.roots.toFinset.filter fun r => u < r ∧ r < v).card := by
    intro m
    induction m with
    | zero =>
      intro u v hau huv hvb hnu hnv hcard0
      have hno : ∀ q ∈ S, ∀ x ∈ Set.Icc u v, q.eval x ≠ 0 := by
        intro q hq x ⟨hux, hxv⟩ hqx
        by_cases hxu : x = u
        · subst hxu; exact hnu q hq hqx
        · by_cases hxv' : x = v
          · subst hxv'; exact hnv q hq hqx
          · have hax : a < x := lt_of_le_of_lt hau (lt_of_le_of_ne hux (Ne.symm hxu))
            have hxb : x < b := lt_of_lt_of_le (lt_of_le_of_ne hxv hxv') hvb
            have hxZ : x ∈ Z := (hZ_spec x hax hxb).mp ⟨q, hq, hqx⟩
            have hxf : x ∈ Z.filter fun r => u < r ∧ r < v :=
              Finset.mem_filter.mpr ⟨hxZ, lt_of_le_of_ne hux (Ne.symm hxu), lt_of_le_of_ne hxv hxv'⟩
            have hempty : (Z.filter fun r => u < r ∧ r < v) = ∅ := Finset.card_eq_zero.mp hcard0
            rw [hempty] at hxf; exact Finset.notMem_empty _ hxf
      have hr0 : (p₀.roots.toFinset.filter fun r => u < r ∧ r < v).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hrm, hux, hxv⟩
        have hqx : p₀.eval x = 0 := (Polynomial.mem_roots (hS.hne_zero p₀ (List.getElem_mem _))).mp (Multiset.mem_toFinset.mp hrm)
        exact hno p₀ (List.getElem_mem _) x ⟨le_of_lt hux, le_of_lt hxv⟩ hqx
      rw [hr0, add_zero]
      exact sturm_local_no_root_const S (le_of_lt huv) hno
    | succ m ih =>
      intro u v hau huv hvb hnu hnv hcard
      let Zuv : Finset ℝ := Z.filter fun r => u < r ∧ r < v
      have hZuv_card : Zuv.card = m + 1 := hcard
      have hZuv_ne : Zuv.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨r₁, hr₁_mem, hr₁_min⟩ := Finset.exists_min_image Zuv id hZuv_ne
      have hr₁_in : u < r₁ ∧ r₁ < v := (Finset.mem_filter.mp hr₁_mem).2
      let Zrest : Finset ℝ := Zuv.erase r₁
      -- Pick separator mid ∈ (r₁, v) strictly smaller than every element of Zrest
      have hmid_ex : ∃ w : ℝ, r₁ < w ∧ w < v ∧ ∀ r ∈ Zrest, w < r := by
        by_cases hre : Zrest.Nonempty
        · obtain ⟨r₂, hr₂_mem, hr₂_min⟩ := Finset.exists_min_image Zrest id hre
          have hr₁_lt_r₂ : r₁ < r₂ := by
            have hle : r₁ ≤ r₂ := hr₁_min r₂ (Finset.mem_erase.mp hr₂_mem).2
            have hne : r₂ ≠ r₁ := (Finset.mem_erase.mp hr₂_mem).1
            exact lt_of_le_of_ne hle hne.symm
          have hr₂_lt_v : r₂ < v := (Finset.mem_filter.mp (Finset.mem_erase.mp hr₂_mem).2).2.2
          refine ⟨(r₁ + r₂) / 2, by linarith, by linarith, fun r hr => ?_⟩
          have : r₂ ≤ r := hr₂_min r hr
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hre
          exact ⟨(r₁ + v) / 2, by linarith, by linarith, fun r hr => by rw [hre] at hr; exact (Finset.notMem_empty _ hr).elim⟩
      obtain ⟨w, hr₁_w, hw_v, hw_lt_rest⟩ := hmid_ex
      have hnw : ∀ q ∈ S, q.eval w ≠ 0 := by
        intro q hq hqw
        have hwZ : w ∈ Z := (hZ_spec w (lt_of_le_of_lt hau (lt_trans hr₁_in.1 hr₁_w)) (lt_of_lt_of_le hw_v hvb)).mp ⟨q, hq, hqw⟩
        have hwZuv : w ∈ Zuv := Finset.mem_filter.mpr ⟨hwZ, lt_trans hr₁_in.1 hr₁_w, hw_v⟩
        have hwRest : w ∈ Zrest := Finset.mem_erase.mpr ⟨ne_of_gt hr₁_w, hwZuv⟩
        exact lt_irrefl w (hw_lt_rest w hwRest)
      have hiso : ∀ q ∈ S, ∀ x ∈ Set.Icc u w, x ≠ r₁ → q.eval x ≠ 0 := by
        intro q hq x ⟨hux, hxw⟩ hxr₁ hqx
        by_cases hxu : x = u
        · subst hxu; exact hnu q hq hqx
        · by_cases hxw' : x = w
          · subst hxw'; exact hnw q hq hqx
          · have hxZ : x ∈ Z := (hZ_spec x (lt_of_le_of_lt hau (lt_of_le_of_ne hux (Ne.symm hxu)))
              (lt_of_lt_of_le (lt_trans (lt_of_le_of_ne hxw hxw') hw_v) hvb)).mp ⟨q, hq, hqx⟩
            have hxZuv : x ∈ Zuv := Finset.mem_filter.mpr ⟨hxZ, lt_of_le_of_ne hux (Ne.symm hxu), lt_trans (lt_of_le_of_ne hxw hxw') hw_v⟩
            have hxRest : x ∈ Zrest := Finset.mem_erase.mpr ⟨hxr₁, hxZuv⟩
            linarith [hw_lt_rest x hxRest]
      have hstep1 := sturm_local_single_crit S hS hau hr₁_in.1 hr₁_w (le_trans (le_of_lt hw_v) hvb) hiso
      have hZwv_eq : (Z.filter fun r => w < r ∧ r < v) = Zrest := by
        ext r
        simp only [Zrest, Zuv, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hrZ, hwr, hrv⟩
          exact ⟨by linarith, hrZ, lt_trans (lt_trans hr₁_in.1 hr₁_w) hwr, hrv⟩
        · rintro ⟨hne, hrZ, hur, hrv⟩
          have hmem_rest : r ∈ Zrest := Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hrZ, hur, hrv⟩⟩
          exact ⟨hrZ, hw_lt_rest r hmem_rest, hrv⟩
      have hZwv_card : (Z.filter fun r => w < r ∧ r < v).card = m := by
        rw [hZwv_eq, Finset.card_erase_of_mem hr₁_mem]
        omega
      have hih := ih w v (le_trans hau (le_of_lt (lt_trans hr₁_in.1 hr₁_w))) hw_v hvb hnw hnv hZwv_card
      have hroots_split : (p₀.roots.toFinset.filter fun r => u < r ∧ r < v).card =
          (if p₀.eval r₁ = 0 then 1 else 0) + (p₀.roots.toFinset.filter fun r => w < r ∧ r < v).card := by
        let Ruv := p₀.roots.toFinset.filter fun r => u < r ∧ r < v
        let Rwv := p₀.roots.toFinset.filter fun r => w < r ∧ r < v
        have hnot_in_Rwv : r₁ ∉ Rwv := by
          intro hm; have := (Finset.mem_filter.mp hm).2.1; linarith
        by_cases hp0_r1 : p₀.eval r₁ = 0
        · have heq_set : Ruv = insert r₁ Rwv := by
            ext r
            simp only [Ruv, Rwv, Finset.mem_insert, Finset.mem_filter, Multiset.mem_toFinset]
            constructor
            · rintro ⟨hrm, hur, hrv⟩
              by_cases hrr1 : r = r₁
              · left; exact hrr1
              · right
                have hr_ev : p₀.eval r = 0 := (Polynomial.mem_roots (hS.hne_zero p₀ (List.getElem_mem _))).mp hrm
                have hrZ : r ∈ Z := (hZ_spec r (lt_of_le_of_lt hau hur) (lt_of_lt_of_le hrv hvb)).mp ⟨p₀, List.getElem_mem _, hr_ev⟩
                have hrRest : r ∈ Zrest := Finset.mem_erase.mpr ⟨hrr1, Finset.mem_filter.mpr ⟨hrZ, hur, hrv⟩⟩
                exact ⟨hrm, hw_lt_rest r hrRest, hrv⟩
            · rintro (rfl | ⟨hrm, hwr, hrv⟩)
              · exact ⟨(Polynomial.mem_roots (hS.hne_zero p₀ (List.getElem_mem _))).mpr hp0_r1, hr₁_in.1, hr₁_in.2⟩
              · exact ⟨hrm, lt_trans (lt_trans hr₁_in.1 hr₁_w) hwr, hrv⟩
          simp only [hp0_r1, ↓reduceIte]
          change Ruv.card = 1 + Rwv.card
          rw [heq_set, Finset.card_insert_of_notMem hnot_in_Rwv]
          omega
        · have heq_set : Ruv = Rwv := by
            ext r
            simp only [Ruv, Rwv, Finset.mem_filter, Multiset.mem_toFinset]
            constructor
            · rintro ⟨hrm, hur, hrv⟩
              have hr_ev : p₀.eval r = 0 := (Polynomial.mem_roots (hS.hne_zero p₀ (List.getElem_mem _))).mp hrm
              have hrr1 : r ≠ r₁ := fun h => hp0_r1 (h ▸ hr_ev)
              have hrZ : r ∈ Z := (hZ_spec r (lt_of_le_of_lt hau hur) (lt_of_lt_of_le hrv hvb)).mp ⟨p₀, List.getElem_mem _, hr_ev⟩
              have hrRest : r ∈ Zrest := Finset.mem_erase.mpr ⟨hrr1, Finset.mem_filter.mpr ⟨hrZ, hur, hrv⟩⟩
              exact ⟨hrm, hw_lt_rest r hrRest, hrv⟩
            · rintro ⟨hrm, hwr, hrv⟩
              exact ⟨hrm, lt_trans (lt_trans hr₁_in.1 hr₁_w) hwr, hrv⟩
          simp only [hp0_r1, ↓reduceIte, zero_add]
          exact congrArg Finset.card heq_set
      change sturmVar S u = sturmVar S w + if p₀.eval r₁ = 0 then 1 else 0 at hstep1
      omega
  have huv_ex : ∃ u v : ℝ, a < u ∧ u < v ∧ v < b ∧
      (∀ r ∈ Z, u < r ∧ r < v) := by
    by_cases hZe : Z.Nonempty
    · obtain ⟨zmin, hzmin_m, hzmin⟩ := Finset.exists_min_image Z id hZe
      obtain ⟨zmax, hzmax_m, hzmax⟩ := Finset.exists_max_image Z id hZe
      have ha_lt_min : a < zmin := by
        rcases Finset.mem_biUnion.mp hzmin_m with ⟨_, _, hf⟩
        exact (Finset.mem_filter.mp hf).2.1
      have hmax_lt_b : zmax < b := by
        rcases Finset.mem_biUnion.mp hzmax_m with ⟨_, _, hf⟩
        exact (Finset.mem_filter.mp hf).2.2
      have hmin_le_max : zmin ≤ zmax := hzmin zmax hzmax_m
      refine ⟨(a + zmin) / 2, (zmax + b) / 2, by linarith, by linarith, by linarith, fun r hr => ?_⟩
      have h1 : zmin ≤ r := hzmin r hr
      have h2 : r ≤ zmax := hzmax r hr
      exact ⟨by linarith, by linarith⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hZe
      exact ⟨(2 * a + b) / 3, (a + 2 * b) / 3, by linarith, by linarith, by linarith,
        fun r hr => by rw [hZe] at hr; exact (Finset.notMem_empty _ hr).elim⟩
  obtain ⟨u, v, hau, huv, hvb, hZ_inside⟩ := huv_ex
  have hnu : ∀ q ∈ S, q.eval u ≠ 0 := by
    intro q hq hqu
    have huZ : u ∈ Z := (hZ_spec u hau (lt_trans huv hvb)).mp ⟨q, hq, hqu⟩
    exact lt_irrefl u (hZ_inside u huZ).1
  have hnv : ∀ q ∈ S, q.eval v ≠ 0 := by
    intro q hq hqv
    have hvZ : v ∈ Z := (hZ_spec v (lt_trans hau huv) hvb).mp ⟨q, hq, hqv⟩
    exact lt_irrefl v (hZ_inside v hvZ).2
  have ha_eq_u : sturmVar S a = sturmVar S u := by
    refine sturm_endpoint_eq S hS ⟨le_rfl, le_of_lt hab⟩ ha0 ?_ (ne_of_gt hau)
    intro q hq t ht hta hqt
    rw [min_eq_left (le_of_lt hau), max_eq_right (le_of_lt hau)] at ht
    have htZ : t ∈ Z := (hZ_spec t (lt_of_le_of_ne ht.1 (Ne.symm hta)) (lt_of_le_of_lt ht.2 (lt_trans huv hvb))).mp ⟨q, hq, hqt⟩
    linarith [ht.2, (hZ_inside t htZ).1]
  have hb_eq_v : sturmVar S b = sturmVar S v := by
    refine sturm_endpoint_eq S hS ⟨le_of_lt hab, le_rfl⟩ hb0 ?_ (ne_of_lt hvb)
    intro q hq t ht htb hqt
    rw [min_eq_right (le_of_lt hvb), max_eq_left (le_of_lt hvb)] at ht
    have htZ : t ∈ Z := (hZ_spec t (lt_of_lt_of_le (lt_trans hau huv) ht.1) (lt_of_le_of_ne ht.2 htb)).mp ⟨q, hq, hqt⟩
    linarith [ht.1, (hZ_inside t htZ).2]
  have hmain := hcore (Z.filter fun r => u < r ∧ r < v).card u v (le_of_lt hau) huv (le_of_lt hvb) hnu hnv rfl
  have hroots_eq : rootsIn = p₀.roots.toFinset.filter fun r => u < r ∧ r < v := by
    ext r
    simp only [rootsIn, Finset.mem_filter, Multiset.mem_toFinset]
    constructor
    · rintro ⟨hrm, har, hrb⟩
      have hr_ev : p₀.eval r = 0 := (Polynomial.mem_roots (hS.hne_zero p₀ (List.getElem_mem _))).mp hrm
      have hrZ : r ∈ Z := (hZ_spec r har hrb).mp ⟨p₀, List.getElem_mem _, hr_ev⟩
      exact ⟨hrm, hZ_inside r hrZ⟩
    · rintro ⟨hrm, hur, hrv⟩
      exact ⟨hrm, lt_trans hau hur, lt_trans hrv hvb⟩
  rw [ha_eq_u, hb_eq_v, hroots_eq]
  exact ⟨hmain, by omega⟩

end
end SturmRealRoots
