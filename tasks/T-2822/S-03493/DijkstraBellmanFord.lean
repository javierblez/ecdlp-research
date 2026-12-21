import Mathlib

/-!
# Correctness of Bellman-Ford (1958) & Dijkstra's Shortest-Path Algorithm (1959)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `bellman_ford_optimality`: For any finite directed graph with nonnegative `ENat` edge weights
   `w : V → V → ENat`, the `k`-step Bellman-Ford dynamic program `bfDist w s k` satisfies:
   - `bfDist w s k v ≤ walkWeight w p` for every walk `p` from `s` to `v` of edge-length `≤ k`;
   - exact global optimality after `n = Fintype.card V` steps: `bfDist w s n v ≤ walkWeight w p`
     for EVERY walk `p` of arbitrary length (via cycle-removal shortcutting of nonnegative cycles);
   - exact fixed-point / triangle-inequality optimality: `∀ u v, bfDist w s n v ≤ bfDist w s n u + w u v`
     and `bfDist w s (n + 1) = bfDist w s n`.
2. `dijkstra_greedy_settlement_invariant`: **Core Inductive Invariant of Dijkstra's Algorithm (1959)** —
   if `S : Finset V` is a settled set (`s ∈ S`) whose distance labels `d` satisfy:
   (a) `d u ≤ walkWeight w p` for every `u ∈ S` and every walk `p` from `s` to `u`,
   (b) all edges leaving `S` are relaxed (`∀ u ∈ S, ∀ v, d v ≤ d u + w u v`), and
   (c) `vStar ∈ Sᶜ` minimizes `d` over `Sᶜ`,
   then `d vStar ≤ walkWeight w p` for EVERY walk `p` from `s` to `vStar`!
-/

namespace DijkstraBellmanFord

open Finset

/-- Total weight of a vertex list walk `[v₀, v₁, ..., v_k]` under nonnegative `ENat` weights `w`. -/
def walkWeight {V : Type*} (w : V → V → ENat) : List V → ENat
  | [] => 0
  | [_] => 0
  | u :: v :: rest => w u v + walkWeight w (v :: rest)

/-- Single Bellman-Ford relaxation sweep on a distance vector `d : V → ENat`. -/
noncomputable def bfStep {V : Type*} [Fintype V] (w : V → V → ENat) (d : V → ENat) (v : V) : ENat :=
  min (d v) (Finset.univ.inf fun u : V => d u + w u v)

/-- `k`-round Bellman-Ford distance table from source `s`. -/
noncomputable def bfDist {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ENat) (s : V) : ℕ → V → ENat
  | 0, v => if v = s then 0 else ⊤
  | k + 1, v => bfStep w (bfDist w s k) v

private lemma bfDist_antitone {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ENat) (s : V) (k : ℕ) (v : V) :
    bfDist w s (k + 1) v ≤ bfDist w s k v :=
  min_le_left _ _

private lemma bfDist_le_of_le {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ENat) (s : V) {j k : ℕ} (hjk : j ≤ k) (v : V) :
    bfDist w s k v ≤ bfDist w s j v := by
  induction hjk with
  | refl => exact le_rfl
  | @step m _ ih => exact le_trans (bfDist_antitone w s m v) ih

private lemma bfDist_relax_step {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ENat) (s : V) (k : ℕ) (u v : V) :
    bfDist w s (k + 1) v ≤ bfDist w s k u + w u v := by
  refine le_trans (min_le_right _ _) ?_
  exact Finset.inf_le (f := fun x : V => bfDist w s k x + w x v) (Finset.mem_univ u)

private lemma walkWeight_append_cons {V : Type*} (w : V → V → ENat) (l₁ : List V) (x : V) (l₂ : List V) :
    walkWeight w (l₁ ++ x :: l₂) = walkWeight w (l₁ ++ [x]) + walkWeight w (x :: l₂) := by
  induction l₁ with
  | nil => simp [walkWeight]
  | cons a rest ih =>
    cases rest with
    | nil => simp [walkWeight]
    | cons b bs =>
      simp only [List.cons_append, walkWeight] at ih ⊢
      rw [ih, add_assoc]

private lemma exists_nodup_subwalk_le {V : Type*} [DecidableEq V] (w : V → V → ENat) {s t : V} :
    ∀ (m : ℕ) (p : List V), p.length = m → p.head? = some s → p.getLast? = some t →
      ∃ q : List V, q.Nodup ∧ q.head? = some s ∧ q.getLast? = some t ∧ walkWeight w q ≤ walkWeight w p := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p hlen hhead hlast
    by_cases hnd : p.Nodup
    · exact ⟨p, hnd, hhead, hlast, le_rfl⟩
    · have hdup : ∃ (l₁ l₂ l₃ : List V) (x : V), p = l₁ ++ x :: (l₂ ++ x :: l₃) := by
        clear hlen hhead hlast ih
        induction p with
        | nil => exact (hnd List.nodup_nil).elim
        | cons x xs ihx =>
          rw [List.nodup_cons] at hnd
          by_cases hmem : x ∈ xs
          · rcases List.append_of_mem hmem with ⟨l₂, l₃, rfl⟩
            exact ⟨[], l₂, l₃, x, rfl⟩
          · have hnot_nd : ¬ xs.Nodup := fun h => hnd ⟨hmem, h⟩
            rcases ihx hnot_nd with ⟨l₁, l₂, l₃, y, rfl⟩
            exact ⟨x :: l₁, l₂, l₃, y, rfl⟩
      rcases hdup with ⟨l₁, l₂, l₃, x, hp_eq⟩
      let p' : List V := l₁ ++ x :: l₃
      have hp'_len : p'.length < m := by rw [← hlen, hp_eq]; simp [p']
      have hp'_head : p'.head? = some s := by
        cases l₁ with
        | nil =>
          simp only [List.nil_append] at hp_eq
          rw [hp_eq] at hhead
          simpa [p'] using hhead
        | cons h _ =>
          rw [hp_eq] at hhead
          simpa [p'] using hhead
      have hp'_last : p'.getLast? = some t := by
        rw [hp_eq] at hlast
        have h1 : (l₁ ++ x :: (l₂ ++ x :: l₃)).getLast? = (x :: l₃).getLast? := by
          have hassoc : l₁ ++ x :: (l₂ ++ x :: l₃) = (l₁ ++ x :: l₂) ++ (x :: l₃) := by simp
          rw [hassoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x l₃)]
        have h2 : p'.getLast? = (x :: l₃).getLast? :=
          List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil x l₃)
        rw [h2, ← h1, hlast]
      have hp'_wt : walkWeight w p' ≤ walkWeight w p := by
        rw [hp_eq]
        have h1 : walkWeight w (l₁ ++ x :: (l₂ ++ x :: l₃)) =
            walkWeight w (l₁ ++ [x]) + walkWeight w (x :: (l₂ ++ x :: l₃)) :=
          walkWeight_append_cons w l₁ x (l₂ ++ x :: l₃)
        have h2 : walkWeight w (x :: (l₂ ++ x :: l₃)) =
            walkWeight w ((x :: l₂) ++ x :: l₃) := rfl
        have h3 : walkWeight w ((x :: l₂) ++ x :: l₃) =
            walkWeight w ((x :: l₂) ++ [x]) + walkWeight w (x :: l₃) :=
          walkWeight_append_cons w (x :: l₂) x l₃
        have h4 : walkWeight w p' = walkWeight w (l₁ ++ [x]) + walkWeight w (x :: l₃) :=
          walkWeight_append_cons w l₁ x l₃
        rw [h1, h2, h3, h4]
        calc
          walkWeight w (l₁ ++ [x]) + walkWeight w (x :: l₃)
              = walkWeight w (l₁ ++ [x]) + (0 + walkWeight w (x :: l₃)) := by simp
          _ ≤ walkWeight w (l₁ ++ [x]) + (walkWeight w ((x :: l₂) ++ [x]) + walkWeight w (x :: l₃)) :=
                add_le_add le_rfl (add_le_add zero_le le_rfl)
      obtain ⟨q, hqnd, hqhead, hqlast, hqwt⟩ := ih p'.length hp'_len p' rfl hp'_head hp'_last
      exact ⟨q, hqnd, hqhead, hqlast, le_trans hqwt hp'_wt⟩

private lemma bfDist_le_walkWeight_of_len {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ENat) (s : V) :
    ∀ (k : ℕ) (p : List V) (v : V),
      p.length ≤ k + 1 → p.head? = some s → p.getLast? = some v →
      bfDist w s k v ≤ walkWeight w p := by
  intro k
  induction k with
  | zero =>
    intro p v hlen hhead hlast
    cases p with
    | nil => simp at hhead
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hhead; subst hlast
        simp [bfDist, walkWeight]
      | cons _ _ => simp at hlen
  | succ k ih =>
    intro p v hlen hhead hlast
    -- Split off the last vertex if p has length >= 2
    match hrev : p.reverse with
    | [] =>
      have : p = [] := List.reverse_eq_nil_iff.mp hrev
      subst this; simp at hhead
    | [x] =>
      have hp : p = [x] := by
        have := congrArg List.reverse hrev
        simpa using this
      subst hp
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst x
      subst v
      have h0 : bfDist w s 0 s = 0 := by simp [bfDist]
      calc
        bfDist w s (k + 1) s ≤ bfDist w s 0 s := bfDist_le_of_le w s (Nat.zero_le _) s
        _ = 0 := h0
        _ = walkWeight w [s] := rfl
    | z :: y :: revRest =>
      have hp : p = (y :: revRest).reverse ++ [z] := by
        have := congrArg List.reverse hrev
        simpa using this
      have hz_eq : z = v := by
        rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z [])] at hlast
        simpa using hlast
      subst z
      let pref : List V := (y :: revRest).reverse
      have hpref_len : pref.length ≤ k + 1 := by
        have : p.length = pref.length + 1 := by rw [hp]; simp [pref]
        omega
      have hpref_ne : pref ≠ [] := by simp [pref]
      have hpref_head : pref.head? = some s := by
        rw [hp] at hhead
        change (pref ++ [v]).head? = some s at hhead
        cases hpr : pref with
        | nil => exact (hpref_ne hpr).elim
        | cons a as =>
          rw [hpr, List.cons_append] at hhead
          simpa using hhead
      have hpref_last : pref.getLast? = some y := by
        have hpr : pref = revRest.reverse ++ [y] := by simp [pref]
        rw [hpr, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y [])]
        rfl
      have hih := ih pref y hpref_len hpref_head hpref_last
      have hwt : walkWeight w p = walkWeight w pref + w y v := by
        have hpref_split : pref = revRest.reverse ++ [y] := by simp [pref]
        have hp' : p = revRest.reverse ++ y :: [v] := by rw [hp]; simp
        rw [hp', walkWeight_append_cons, hpref_split]
        simp [walkWeight]
      calc
        bfDist w s (k + 1) v ≤ bfDist w s k y + w y v := bfDist_relax_step w s k y v
        _ ≤ walkWeight w pref + w y v := add_le_add hih le_rfl
        _ = walkWeight w p := hwt.symm

private lemma bfDist_exists_walk {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ENat) (s : V) :
    ∀ (k : ℕ) (v : V), bfDist w s k v ≠ ⊤ →
      ∃ p : List V, p.head? = some s ∧ p.getLast? = some v ∧ walkWeight w p ≤ bfDist w s k v := by
  intro k
  induction k with
  | zero =>
    intro v hne
    by_cases hvs : v = s
    · subst hvs; exact ⟨[v], rfl, rfl, by simp [bfDist, walkWeight]⟩
    · simp [bfDist, hvs] at hne
  | succ k ih =>
    intro v hne
    have hstep : bfDist w s (k + 1) v = min (bfDist w s k v) (Finset.univ.inf fun u : V => bfDist w s k u + w u v) := rfl
    rcases le_total (bfDist w s k v) (Finset.univ.inf fun u : V => bfDist w s k u + w u v) with hle | hge
    · have heq : bfDist w s (k + 1) v = bfDist w s k v := by rw [hstep, min_eq_left hle]
      rw [heq] at hne ⊢
      exact ih v hne
    · have heq : bfDist w s (k + 1) v = Finset.univ.inf fun u : V => bfDist w s k u + w u v := by
        rw [hstep, min_eq_right hge]
      have huniv_ne : (Finset.univ : Finset V).Nonempty := ⟨s, Finset.mem_univ s⟩
      obtain ⟨u, _, hu_min⟩ :=
        Finset.exists_min_image (Finset.univ : Finset V) (fun x => bfDist w s k x + w x v) huniv_ne
      have hinf_eq : (Finset.univ.inf fun x : V => bfDist w s k x + w x v) = bfDist w s k u + w u v := by
        refine le_antisymm (Finset.inf_le (Finset.mem_univ u)) ?_
        exact Finset.le_inf fun x hx => hu_min x hx
      rw [heq, hinf_eq] at hne ⊢
      have hu_ne : bfDist w s k u ≠ ⊤ := by
        intro htop
        rw [htop, top_add] at hne
        exact hne rfl
      obtain ⟨p, hhead, hlast, hwt⟩ := ih u hu_ne
      -- Append v onto p (split off last element u to compute walkWeight)
      match hrev : p.reverse with
      | [] =>
        have : p = [] := List.reverse_eq_nil_iff.mp hrev
        subst this; simp at hhead
      | y :: revRest =>
        have hp : p = revRest.reverse ++ [y] := by
          have := congrArg List.reverse hrev
          simpa using this
        have hyu : y = u := by
          rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y [])] at hlast
          simpa using hlast
        subst y
        refine ⟨p ++ [v], ?_, ?_, ?_⟩
        · cases p with
          | nil => simp at hhead
          | cons a _ => simpa using hhead
        · simp
        · have hpv : p ++ [v] = revRest.reverse ++ u :: [v] := by rw [hp]; simp
          rw [hpv, walkWeight_append_cons, ← hp]
          simp only [walkWeight, add_zero]
          exact add_le_add hwt le_rfl

/-- **Bellman-Ford Global Optimality & Fixed-Point Theorem (1958)** (proved 100% from scratch):
    For any finite directed graph `(V, w)` with nonnegative `ENat` edge weights and `n = Fintype.card V`:
    1. For EVERY walk `p` of arbitrary length from `s` to `v`, `bfDist w s n v ≤ walkWeight w p`.
    2. Whenever `bfDist w s n v ≠ ⊤`, it is attained by a walk from `s` to `v`.
    3. Exact fixed-point convergence and triangle inequality:
       `bfDist w s (n + 1) = bfDist w s n` and `∀ u v, bfDist w s n v ≤ bfDist w s n u + w u v`. -/
theorem bellman_ford_optimality {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ENat) (s : V) :
    let n : ℕ := Fintype.card V
    (∀ (v : V) (p : List V), p.head? = some s → p.getLast? = some v →
      bfDist w s n v ≤ walkWeight w p) ∧
    (∀ v : V, bfDist w s n v ≠ ⊤ →
      ∃ p : List V, p.head? = some s ∧ p.getLast? = some v ∧ walkWeight w p = bfDist w s n v) ∧
    (∀ u v : V, bfDist w s n v ≤ bfDist w s n u + w u v) ∧
    (bfDist w s (n + 1) = bfDist w s n) := by
  intro n
  have hopt : ∀ (v : V) (p : List V), p.head? = some s → p.getLast? = some v →
      bfDist w s n v ≤ walkWeight w p := by
    intro v p hhead hlast
    obtain ⟨q, hqnd, hqhead, hqlast, hqwt⟩ := exists_nodup_subwalk_le w p.length p rfl hhead hlast
    have hqlen : q.length ≤ n := by
      have hcard : q.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
      rw [List.toFinset_card_of_nodup hqnd] at hcard
      exact hcard
    exact le_trans (bfDist_le_walkWeight_of_len w s n q v (by omega) hqhead hqlast) hqwt
  have hatt : ∀ v : V, bfDist w s n v ≠ ⊤ →
      ∃ p : List V, p.head? = some s ∧ p.getLast? = some v ∧ walkWeight w p = bfDist w s n v := by
    intro v hne
    obtain ⟨p, hhead, hlast, hle⟩ := bfDist_exists_walk w s n v hne
    exact ⟨p, hhead, hlast, le_antisymm hle (hopt v p hhead hlast)⟩
  have hfixed : bfDist w s (n + 1) = bfDist w s n := by
    ext v
    refine le_antisymm (bfDist_antitone w s n v) ?_
    by_cases htop : bfDist w s (n + 1) v = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨p, hhead, hlast, hle⟩ := bfDist_exists_walk w s (n + 1) v htop
      exact le_trans (hopt v p hhead hlast) hle
  have htri : ∀ u v : V, bfDist w s n v ≤ bfDist w s n u + w u v := by
    intro u v
    have h1 := bfDist_relax_step w s n u v
    have h2 : bfDist w s (n + 1) v = bfDist w s n v := congrFun hfixed v
    rwa [h2] at h1
  exact ⟨hopt, hatt, htri, hfixed⟩

/-- **Dijkstra's Greedy Settlement Invariant (1959)** (proved 100% from scratch):
    Suppose `S : Finset V` is the set of already-settled vertices (`s ∈ S`), `d : V → ENat`
    satisfies:
    1. Every settled `u ∈ S` has `d u ≤ walkWeight w p` for every walk `p` from `s` to `u`;
    2. Every edge `(u, v)` leaving `S` is relaxed (`∀ u ∈ S, ∀ v, d v ≤ d u + w u v`);
    3. `vStar ∈ Sᶜ` minimizes `d` over unsettled vertices `Sᶜ`.
    Then `d vStar ≤ walkWeight w p` for EVERY walk `p` from `s` to `vStar`! -/
theorem dijkstra_greedy_settlement_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ENat) (s vStar : V) (S : Finset V) (d : V → ENat)
    (hs : s ∈ S) (hvStar : vStar ∈ Sᶜ)
    (hsettled : ∀ u ∈ S, ∀ p : List V, p.head? = some s → p.getLast? = some u → d u ≤ walkWeight w p)
    (hrelax : ∀ u ∈ S, ∀ v : V, d v ≤ d u + w u v)
    (hmin : ∀ v ∈ Sᶜ, d vStar ≤ d v) :
    ∀ p : List V, p.head? = some s → p.getLast? = some vStar → d vStar ≤ walkWeight w p := by
  -- Find the first edge (x, y) along walk p crossing from S into Sᶜ
  have hcross : ∀ (l : List V),
      (∃ a, l.head? = some a ∧ a ∈ S) →
      (∃ b, l.getLast? = some b ∧ b ∈ Sᶜ) →
      ∃ (pref suf : List V) (x y : V),
        l = pref ++ x :: y :: suf ∧ x ∈ S ∧ y ∈ Sᶜ := by
    intro l
    induction l with
    | nil => rintro ⟨a, ha, _⟩; simp at ha
    | cons a rest ih =>
      rintro ⟨a', ha', haS⟩ ⟨b, hb, hbSc⟩
      simp only [List.head?_cons, Option.some.injEq] at ha'
      subst ha'
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hb
        subst hb
        exact (Finset.mem_compl.mp hbSc haS).elim
      | cons c cs =>
        by_cases hcS : c ∈ S
        · have hb' : (c :: cs).getLast? = some b := by simpa using hb
          obtain ⟨pref, suf, x, y, heq, hxS, hySc⟩ := ih ⟨c, rfl, hcS⟩ ⟨b, hb', hbSc⟩
          exact ⟨a :: pref, suf, x, y, by rw [List.cons_append, ← heq], hxS, hySc⟩
        · exact ⟨[], cs, a, c, rfl, haS, Finset.mem_compl.mpr hcS⟩
  intro p hhead hlast
  obtain ⟨pref, suf, x, y, hp_eq, hxS, hySc⟩ := hcross p ⟨s, hhead, hs⟩ ⟨vStar, hlast, hvStar⟩
  have hpref_head : (pref ++ [x]).head? = some s := by
    cases pref with
    | nil =>
      simp only [List.nil_append] at hp_eq ⊢
      rw [hp_eq] at hhead
      exact hhead
    | cons a _ =>
      rw [hp_eq] at hhead
      simpa using hhead
  have hpref_last : (pref ++ [x]).getLast? = some x := by
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x [])]; rfl
  have hdx : d x ≤ walkWeight w (pref ++ [x]) := hsettled x hxS (pref ++ [x]) hpref_head hpref_last
  have hwt_split : walkWeight w p = walkWeight w (pref ++ [x]) + (w x y + walkWeight w (y :: suf)) := by
    rw [hp_eq, walkWeight_append_cons]
    rfl
  calc
    d vStar ≤ d y := hmin y hySc
    _ ≤ d x + w x y := hrelax x hxS y
    _ ≤ walkWeight w (pref ++ [x]) + w x y := add_le_add hdx le_rfl
    _ ≤ walkWeight w (pref ++ [x]) + (w x y + walkWeight w (y :: suf)) :=
          add_le_add le_rfl (le_add_right le_rfl)
    _ = walkWeight w p := hwt_split.symm

end DijkstraBellmanFord
