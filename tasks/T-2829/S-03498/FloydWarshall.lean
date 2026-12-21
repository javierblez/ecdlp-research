import Mathlib

/-!
# Floyd-Warshall All-Pairs Shortest-Path Dynamic Programming Correctness (1962)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `fwDist_le_walkWeight_internal`: For every `k : ℕ`, vertices `i j : Fin n`, and every directed
   walk `p` from `i` to `j` whose internal vertices all satisfy `v.val < k`,
   `fwDist w k i j ≤ walkWeight w p` (proved via the `fwDist (k+1) i k = fwDist k i k` pivot
   invariance and strong induction on walk length).
2. `fwDist_exists_walk`: Every finite entry `fwDist w k i j ≠ ⊤` is attained by a valid walk from
   `i` to `j` whose internal vertices all have index `< k`.
3. `floyd_warshall_all_pairs_optimality`: Full **Floyd-Warshall Theorem (1962)** at `k = n`:
   - Global optimality `fwDist w n i j ≤ walkWeight w p` over ALL directed walks `p` of arbitrary length;
   - Exact walk attainment for every reachable pair `(i, j)`;
   - Zero self-distance `fwDist w n i i = 0`;
   - All-pairs triangle inequality `fwDist w n i j ≤ fwDist w n i m + fwDist w n m j`;
   - Tropical (min-plus) matrix squaring idempotence:
     `(Finset.univ.inf fun m => fwDist w n i m + fwDist w n m j) = fwDist w n i j`.
-/

namespace FloydWarshall

open Finset

/-- Total weight of a directed vertex-list walk under nonnegative `ENat` edge weights `w`. -/
def walkWeight {n : ℕ} (w : Fin n → Fin n → ENat) : List (Fin n) → ENat
  | [] => 0
  | [_] => 0
  | u :: v :: rest => w u v + walkWeight w (v :: rest)

/-- All strictly internal vertices of a walk have index `< k`. -/
def InternalLt {n : ℕ} (k : ℕ) : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | _ :: v :: x :: rest => v.val < k ∧ InternalLt k (v :: x :: rest)

/-- `k`-pivot Floyd-Warshall all-pairs distance matrix on `Fin n`. -/
noncomputable def fwDist {n : ℕ} (w : Fin n → Fin n → ENat) : ℕ → Fin n → Fin n → ENat
  | 0, i, j => if i = j then 0 else w i j
  | k + 1, i, j =>
      if h : k < n then
        min (fwDist w k i j) (fwDist w k i ⟨k, h⟩ + fwDist w k ⟨k, h⟩ j)
      else
        fwDist w k i j

private lemma walkWeight_append_cons {n : ℕ} (w : Fin n → Fin n → ENat)
    (l₁ : List (Fin n)) (x : Fin n) (l₂ : List (Fin n)) :
    walkWeight w (l₁ ++ x :: l₂) = walkWeight w (l₁ ++ [x]) + walkWeight w (x :: l₂) := by
  induction l₁ with
  | nil => simp [walkWeight]
  | cons a rest ih =>
    cases rest with
    | nil => simp [walkWeight]
    | cons b bs =>
      simp only [List.cons_append, walkWeight] at ih ⊢
      rw [ih, add_assoc]

private lemma internalLt_mono {n : ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ∀ p : List (Fin n), InternalLt k₁ p → InternalLt k₂ p := by
  intro p
  induction p with
  | nil => intro _; trivial
  | cons a rest ih =>
    cases rest with
    | nil => intro _; trivial
    | cons b bs =>
      cases bs with
      | nil => intro _; trivial
      | cons c cs =>
        intro h
        exact ⟨lt_of_lt_of_le h.1 hk, ih h.2⟩

private lemma internalLt_of_ge {n : ℕ} {k : ℕ} (hk : n ≤ k) :
    ∀ p : List (Fin n), InternalLt k p := by
  intro p
  induction p with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b bs =>
      cases bs with
      | nil => trivial
      | cons c cs =>
        exact ⟨lt_of_lt_of_le b.isLt hk, ih⟩

private lemma internalLt_append_cons {n : ℕ} {k : ℕ} {m : Fin n} (hm : m.val < k) :
    ∀ (l₁ : List (Fin n)) (l₂ : List (Fin n)),
      InternalLt k (l₁ ++ [m]) → InternalLt k (m :: l₂) → InternalLt k (l₁ ++ m :: l₂) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ h2
    exact h2
  | cons a rest ih =>
    intro l₂ h1 h2
    cases rest with
    | nil =>
      cases l₂ with
      | nil => trivial
      | cons c cs =>
        exact ⟨hm, h2⟩
    | cons b bs =>
      cases bs with
      | nil =>
        simp only [List.cons_append, List.nil_append] at h1 ⊢
        exact ⟨h1.1, ih l₂ h1.2 h2⟩
      | cons d ds =>
        simp only [List.cons_append] at h1 ⊢
        exact ⟨h1.1, ih l₂ h1.2 h2⟩

private lemma split_of_not_internalLt {n : ℕ} {k : ℕ} (hk : k < n) :
    ∀ p : List (Fin n), InternalLt (k + 1) p → ¬ InternalLt k p →
      ∃ (pref suf : List (Fin n)),
        pref ≠ [] ∧ suf ≠ [] ∧
        p = pref ++ ⟨k, hk⟩ :: suf ∧
        InternalLt (k + 1) (pref ++ [⟨k, hk⟩]) ∧
        InternalLt (k + 1) (⟨k, hk⟩ :: suf) := by
  intro p
  induction p with
  | nil => intro _ hnot; exact (hnot trivial).elim
  | cons a rest ih =>
    cases rest with
    | nil => intro _ hnot; exact (hnot trivial).elim
    | cons b bs =>
      cases bs with
      | nil => intro _ hnot; exact (hnot trivial).elim
      | cons c cs =>
        intro hlt1 hnotk
        rcases hlt1 with ⟨hb_lt, htail_lt⟩
        by_cases hbk : b.val < k
        · have hnot_tail : ¬ InternalLt k (b :: c :: cs) := fun ht => hnotk ⟨hbk, ht⟩
          obtain ⟨pref, suf, hpne, hsne, heq, hpref_lt, hsuf_lt⟩ := ih htail_lt hnot_tail
          refine ⟨a :: pref, suf, List.cons_ne_nil a pref, hsne, ?_, ?_, hsuf_lt⟩
          · simp only [List.cons_append, heq]
          · cases pref with
            | nil => exact (hpne rfl).elim
            | cons d ds =>
              have hdb : d = b := by
                have := congrArg List.head? heq
                simpa using this.symm
              subst hdb
              cases ds with
              | nil =>
                simp only [List.cons_append, List.nil_append] at hpref_lt ⊢
                exact ⟨hb_lt, hpref_lt⟩
              | cons e es =>
                simp only [List.cons_append] at hpref_lt ⊢
                exact ⟨hb_lt, hpref_lt⟩
        · have hbm : b = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
          subst hbm
          refine ⟨[a], c :: cs, List.cons_ne_nil a [], List.cons_ne_nil c cs, rfl, trivial, htail_lt⟩

private lemma fwDist_antitone {n : ℕ} (w : Fin n → Fin n → ENat) (k : ℕ) (i j : Fin n) :
    fwDist w (k + 1) i j ≤ fwDist w k i j := by
  simp only [fwDist]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

private lemma fwDist_succ_pivot_right {n : ℕ} (w : Fin n → Fin n → ENat) (k : ℕ) (hk : k < n) (i : Fin n) :
    fwDist w (k + 1) i ⟨k, hk⟩ = fwDist w k i ⟨k, hk⟩ := by
  simp only [fwDist, hk, ↓reduceDIte]
  exact min_eq_left (le_add_right le_rfl)

private lemma fwDist_succ_pivot_left {n : ℕ} (w : Fin n → Fin n → ENat) (k : ℕ) (hk : k < n) (j : Fin n) :
    fwDist w (k + 1) ⟨k, hk⟩ j = fwDist w k ⟨k, hk⟩ j := by
  simp only [fwDist, hk, ↓reduceDIte]
  exact min_eq_left (le_add_left le_rfl)

/-- **Floyd-Warshall Restricted-Pivot Lower Bound**:
    For every `k : ℕ`, every pair `(i, j)`, and every walk `p` from `i` to `j` whose internal
    vertices all have index `< k`, `fwDist w k i j ≤ walkWeight w p`. -/
theorem fwDist_le_walkWeight_internal {n : ℕ} (w : Fin n → Fin n → ENat) :
    ∀ (k : ℕ) (i j : Fin n) (p : List (Fin n)),
      p.head? = some i → p.getLast? = some j → InternalLt k p →
      fwDist w k i j ≤ walkWeight w p := by
  intro k
  induction k with
  | zero =>
    intro i j p hhead hlast hint
    cases p with
    | nil => simp at hhead
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hhead; subst hlast
        simp [fwDist, walkWeight]
      | cons b bs =>
        cases bs with
        | nil =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
          subst a; subst b
          simp only [fwDist, walkWeight, add_zero]
          by_cases hij : i = j
          · simp [hij]
          · simp [hij]
        | cons c cs =>
          exact (Nat.not_lt_zero b.val hint.1).elim
  | succ k ih =>
    by_cases hk : k < n
    · -- Strong induction on walk length L for pivot level k + 1
      suffices hlen : ∀ (L : ℕ) (i j : Fin n) (p : List (Fin n)),
          p.length = L → p.head? = some i → p.getLast? = some j → InternalLt (k + 1) p →
          fwDist w (k + 1) i j ≤ walkWeight w p by
        intro i j p hhead hlast hint
        exact hlen p.length i j p rfl hhead hlast hint
      intro L
      induction L using Nat.strong_induction_on with
      | ind L ihL =>
        intro i j p hpL hhead hlast hint
        by_cases hintk : InternalLt k p
        · exact le_trans (fwDist_antitone w k i j) (ih i j p hhead hlast hintk)
        · obtain ⟨pref, suf, hpne, hsne, hp_eq, hpref_lt, hsuf_lt⟩ :=
            split_of_not_internalLt hk p hint hintk
          let m : Fin n := ⟨k, hk⟩
          have hpref_len : (pref ++ [m]).length < L := by
            rw [← hpL, hp_eq]
            have hsp : 0 < suf.length := List.length_pos_of_ne_nil hsne
            simp
            omega
          have hsuf_len : (m :: suf).length < L := by
            rw [← hpL, hp_eq]
            have hpp : 0 < pref.length := List.length_pos_of_ne_nil hpne
            simp
            omega
          have hpref_head : (pref ++ [m]).head? = some i := by
            cases hpr : pref with
            | nil => exact (hpne hpr).elim
            | cons a as =>
              rw [hpr] at hp_eq
              rw [hp_eq] at hhead
              simpa using hhead
          have hpref_last : (pref ++ [m]).getLast? = some m := by
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil m [])]; rfl
          have hsuf_head : (m :: suf).head? = some m := rfl
          have hsuf_last : (m :: suf).getLast? = some j := by
            rw [hp_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil m suf)] at hlast
            exact hlast
          have h1 : fwDist w k i m ≤ walkWeight w (pref ++ [m]) := by
            rw [← fwDist_succ_pivot_right w k hk i]
            exact ihL (pref ++ [m]).length hpref_len i m (pref ++ [m]) rfl hpref_head hpref_last hpref_lt
          have h2 : fwDist w k m j ≤ walkWeight w (m :: suf) := by
            rw [← fwDist_succ_pivot_left w k hk j]
            exact ihL (m :: suf).length hsuf_len m j (m :: suf) rfl hsuf_head hsuf_last hsuf_lt
          have hstep : fwDist w (k + 1) i j ≤ fwDist w k i m + fwDist w k m j := by
            simp only [fwDist, hk, ↓reduceDIte]
            exact min_le_right _ _
          calc
            fwDist w (k + 1) i j ≤ fwDist w k i m + fwDist w k m j := hstep
            _ ≤ walkWeight w (pref ++ [m]) + walkWeight w (m :: suf) := add_le_add h1 h2
            _ = walkWeight w p := by
                  rw [hp_eq]
                  exact (walkWeight_append_cons w pref m suf).symm
    · intro i j p hhead hlast _
      have hge : n ≤ k := Nat.le_of_not_lt hk
      have hintk : InternalLt k p := internalLt_of_ge hge p
      simp only [fwDist, hk, ↓reduceDIte]
      exact ih i j p hhead hlast hintk

/-- **Floyd-Warshall Walk Attainment**:
    Every finite entry `fwDist w k i j ≠ ⊤` is witnessed by an actual directed walk from `i` to `j`
    whose internal vertices all have index `< k`. -/
theorem fwDist_exists_walk {n : ℕ} (w : Fin n → Fin n → ENat) :
    ∀ (k : ℕ) (i j : Fin n), fwDist w k i j ≠ ⊤ →
      ∃ p : List (Fin n), p.head? = some i ∧ p.getLast? = some j ∧
        InternalLt k p ∧ walkWeight w p ≤ fwDist w k i j := by
  intro k
  induction k with
  | zero =>
    intro i j hne
    by_cases hij : i = j
    · subst hij
      exact ⟨[i], rfl, rfl, trivial, by simp [fwDist, walkWeight]⟩
    · exact ⟨[i, j], rfl, rfl, trivial, by simp [fwDist, hij, walkWeight]⟩
  | succ k ih =>
    intro i j hne
    by_cases hk : k < n
    · let m : Fin n := ⟨k, hk⟩
      have hdef : fwDist w (k + 1) i j = min (fwDist w k i j) (fwDist w k i m + fwDist w k m j) := by
        simp only [fwDist, hk, ↓reduceDIte, m]
      rcases le_total (fwDist w k i j) (fwDist w k i m + fwDist w k m j) with hle | hge
      · have heq : fwDist w (k + 1) i j = fwDist w k i j := by rw [hdef, min_eq_left hle]
        rw [heq] at hne ⊢
        obtain ⟨p, hhead, hlast, hint, hwt⟩ := ih i j hne
        exact ⟨p, hhead, hlast, internalLt_mono (Nat.le_succ k) p hint, hwt⟩
      · have heq : fwDist w (k + 1) i j = fwDist w k i m + fwDist w k m j := by
          rw [hdef, min_eq_right hge]
        rw [heq] at hne ⊢
        have hne1 : fwDist w k i m ≠ ⊤ := by
          intro htop; rw [htop, top_add] at hne; exact hne rfl
        have hne2 : fwDist w k m j ≠ ⊤ := by
          intro htop; rw [htop, add_top] at hne; exact hne rfl
        obtain ⟨p₁, hhead1, hlast1, hint1, hwt1⟩ := ih i m hne1
        obtain ⟨p₂, hhead2, hlast2, hint2, hwt2⟩ := ih m j hne2
        -- Split p₁ = pref ++ [m] and p₂ = m :: suf
        match hrev : p₁.reverse with
        | [] =>
          have : p₁ = [] := List.reverse_eq_nil_iff.mp hrev
          subst this; simp at hhead1
        | y :: revRest =>
          have hp1 : p₁ = revRest.reverse ++ [y] := by
            have := congrArg List.reverse hrev
            simpa using this
          have hym : y = m := by
            rw [hp1, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y [])] at hlast1
            simpa using hlast1
          subst y
          cases p₂ with
          | nil => simp at hhead2
          | cons z suf =>
            simp only [List.head?_cons, Option.some.injEq] at hhead2
            subst z
            let p : List (Fin n) := revRest.reverse ++ m :: suf
            refine ⟨p, ?_, ?_, ?_, ?_⟩
            · cases hrr : revRest.reverse with
              | nil =>
                rw [hrr, List.nil_append] at hp1
                rw [hp1] at hhead1
                simpa [p, hrr] using hhead1
              | cons a _ =>
                rw [hrr, List.cons_append] at hp1
                rw [hp1] at hhead1
                simpa [p, hrr] using hhead1
            · dsimp only [p]
              rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil m suf)]
              exact hlast2
            · refine internalLt_append_cons (k := k + 1) (m := m) (by dsimp [m]; omega) revRest.reverse suf ?_ ?_
              · rw [← hp1]; exact internalLt_mono (Nat.le_succ k) p₁ hint1
              · exact internalLt_mono (Nat.le_succ k) (m :: suf) hint2
            · rw [show walkWeight w p = walkWeight w (revRest.reverse ++ [m]) + walkWeight w (m :: suf) from
                    walkWeight_append_cons w revRest.reverse m suf, ← hp1]
              exact add_le_add hwt1 hwt2
    · have heq : fwDist w (k + 1) i j = fwDist w k i j := by simp [fwDist, hk]
      rw [heq] at hne ⊢
      obtain ⟨p, hhead, hlast, hint, hwt⟩ := ih i j hne
      exact ⟨p, hhead, hlast, internalLt_mono (Nat.le_succ k) p hint, hwt⟩

/-- **Floyd-Warshall All-Pairs Shortest-Path Theorem (1962)** (proved 100% from scratch):
    For any finite directed graph `(Fin n, w)` with nonnegative `ENat` edge weights:
    1. Global optimality over ALL directed walks `p` of arbitrary length:
       `fwDist w n i j ≤ walkWeight w p`.
    2. Exact walk attainment whenever `fwDist w n i j ≠ ⊤`.
    3. Zero diagonal: `fwDist w n i i = 0`.
    4. All-pairs triangle inequality: `fwDist w n i j ≤ fwDist w n i m + fwDist w n m j`.
    5. Tropical (min-plus) squaring idempotence:
       `(Finset.univ.inf fun m => fwDist w n i m + fwDist w n m j) = fwDist w n i j`. -/
theorem floyd_warshall_all_pairs_optimality {n : ℕ} (w : Fin n → Fin n → ENat) :
    (∀ (i j : Fin n) (p : List (Fin n)), p.head? = some i → p.getLast? = some j →
      fwDist w n i j ≤ walkWeight w p) ∧
    (∀ (i j : Fin n), fwDist w n i j ≠ ⊤ →
      ∃ p : List (Fin n), p.head? = some i ∧ p.getLast? = some j ∧ walkWeight w p = fwDist w n i j) ∧
    (∀ i : Fin n, fwDist w n i i = 0) ∧
    (∀ i m j : Fin n, fwDist w n i j ≤ fwDist w n i m + fwDist w n m j) ∧
    (∀ i j : Fin n, (Finset.univ.inf fun m : Fin n => fwDist w n i m + fwDist w n m j) = fwDist w n i j) := by
  have hopt : ∀ (i j : Fin n) (p : List (Fin n)), p.head? = some i → p.getLast? = some j →
      fwDist w n i j ≤ walkWeight w p := fun i j p hh hl =>
    fwDist_le_walkWeight_internal w n i j p hh hl (internalLt_of_ge le_rfl p)
  have hatt : ∀ (i j : Fin n), fwDist w n i j ≠ ⊤ →
      ∃ p : List (Fin n), p.head? = some i ∧ p.getLast? = some j ∧ walkWeight w p = fwDist w n i j := by
    intro i j hne
    obtain ⟨p, hh, hl, _, hle⟩ := fwDist_exists_walk w n i j hne
    exact ⟨p, hh, hl, le_antisymm hle (hopt i j p hh hl)⟩
  have hdiag : ∀ i : Fin n, fwDist w n i i = 0 := by
    intro i
    exact le_antisymm (hopt i i [i] rfl rfl) zero_le
  have htri : ∀ i m j : Fin n, fwDist w n i j ≤ fwDist w n i m + fwDist w n m j := by
    intro i m j
    by_cases h1 : fwDist w n i m = ⊤
    · rw [h1, top_add]; exact le_top
    · by_cases h2 : fwDist w n m j = ⊤
      · rw [h2, add_top]; exact le_top
      · obtain ⟨p₁, hh1, hl1, hw1⟩ := hatt i m h1
        obtain ⟨p₂, hh2, hl2, hw2⟩ := hatt m j h2
        match hrev : p₁.reverse with
        | [] =>
          have : p₁ = [] := List.reverse_eq_nil_iff.mp hrev
          subst this; simp at hh1
        | y :: revRest =>
          have hp1 : p₁ = revRest.reverse ++ [y] := by
            have := congrArg List.reverse hrev
            simpa using this
          have hym : y = m := by
            rw [hp1, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y [])] at hl1
            simpa using hl1
          subst y
          cases p₂ with
          | nil => simp at hh2
          | cons z suf =>
            simp only [List.head?_cons, Option.some.injEq] at hh2
            subst z
            let p : List (Fin n) := revRest.reverse ++ m :: suf
            have hhp : p.head? = some i := by
              cases hrr : revRest.reverse with
              | nil =>
                rw [hrr, List.nil_append] at hp1
                rw [hp1] at hh1
                simpa [p, hrr] using hh1
              | cons a _ =>
                rw [hrr, List.cons_append] at hp1
                rw [hp1] at hh1
                simpa [p, hrr] using hh1
            have hlp : p.getLast? = some j := by
              dsimp only [p]
              rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil m suf)]
              exact hl2
            calc
              fwDist w n i j ≤ walkWeight w p := hopt i j p hhp hlp
              _ = walkWeight w p₁ + walkWeight w (m :: suf) := by
                    rw [show walkWeight w p = walkWeight w (revRest.reverse ++ [m]) + walkWeight w (m :: suf) from
                          walkWeight_append_cons w revRest.reverse m suf, ← hp1]
              _ = fwDist w n i m + fwDist w n m j := by rw [hw1, hw2]
  have hidem : ∀ i j : Fin n,
      (Finset.univ.inf fun m : Fin n => fwDist w n i m + fwDist w n m j) = fwDist w n i j := by
    intro i j
    refine le_antisymm ?_ (Finset.le_inf fun m _ => htri i m j)
    calc
      (Finset.univ.inf fun m : Fin n => fwDist w n i m + fwDist w n m j)
          ≤ fwDist w n i i + fwDist w n i j := Finset.inf_le (Finset.mem_univ i)
      _ = fwDist w n i j := by rw [hdiag i, zero_add]
  exact ⟨hopt, hatt, hdiag, htri, hidem⟩

end FloydWarshall
