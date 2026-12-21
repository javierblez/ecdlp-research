import Mathlib

/-!
# Ford-Fulkerson Max-Flow Min-Cut & Integrality Theorem (1956)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `max_flow_le_min_cut`: **Weak Duality** — for every valid skew-symmetric integer flow `f` on a
   finite capacitated network `(V, cap, s, t)` (`s ≠ t`) and every `s-t` cut `S` (`s ∈ S`, `t ∉ S`),
   `flowVal f s = ∑ u ∈ S, ∑ v ∈ Sᶜ, f u v ≤ cutCap cap S`.
2. `augment_or_min_cut`: **Ford-Fulkerson Residual Dichotomy** — for every valid integer flow `f`,
   either the residual-reachable set `R` forms an `s-t` cut with `flowVal f s = cutCap cap R`,
   or there exists a valid integer flow `f'` with `flowVal f' s = flowVal f s + 1` (constructed via
   a simple augmenting path in the residual graph).
3. `ford_fulkerson_max_flow_min_cut`: **Full Max-Flow Min-Cut & Integrality Theorem (1956)** —
   every finite network with nonnegative integer capacities admits an integer flow `f` and an
   `s-t` cut `S` achieving exact equality `flowVal f s = cutCap cap S`, simultaneously maximizing
   flow value over all valid flows and minimizing cut capacity over all `s-t` cuts.
-/

namespace MaxFlowMinCut

open Finset

/-- Valid skew-symmetric integer flow on `(V, cap, s, t)`. -/
def IsFlow {V : Type*} [Fintype V] (cap : V → V → ℕ) (s t : V) (f : V → V → ℤ) : Prop :=
  (∀ u v, f u v = -f v u) ∧
  (∀ u v, f u v ≤ (cap u v : ℤ)) ∧
  (∀ u, u ≠ s → u ≠ t → ∑ v : V, f u v = 0)

/-- Net flow value leaving source `s`. -/
def flowVal {V : Type*} [Fintype V] (f : V → V → ℤ) (s : V) : ℤ :=
  ∑ v : V, f s v

/-- Capacity of an `s-t` cut `S : Finset V`. -/
def cutCap {V : Type*} [Fintype V] [DecidableEq V] (cap : V → V → ℕ) (S : Finset V) : ℤ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, (cap u v : ℤ)

private lemma skew_sum_eq_zero {V : Type*} [DecidableEq V]
    (f : V → V → ℤ) (hskew : ∀ u v, f u v = -f v u) (S : Finset V) :
    ∑ u ∈ S, ∑ v ∈ S, f u v = 0 := by
  have h1 : (∑ u ∈ S, ∑ v ∈ S, f u v) = -(∑ u ∈ S, ∑ v ∈ S, f u v) := by
    calc
      ∑ u ∈ S, ∑ v ∈ S, f u v = ∑ u ∈ S, ∑ v ∈ S, (-f v u) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hskew u v
      _ = -(∑ u ∈ S, ∑ v ∈ S, f v u) := by simp [Finset.sum_neg_distrib]
      _ = -(∑ v ∈ S, ∑ u ∈ S, f v u) := by rw [Finset.sum_comm]
  linarith

/-- **Net Flow Across Any `s-t` Cut & Weak Duality**:
    For every valid flow `f` and every `s-t` cut `S` (`s ∈ S`, `t ∉ S`):
    1. `flowVal f s = ∑ u ∈ S, ∑ v ∈ Sᶜ, f u v`.
    2. `flowVal f s ≤ cutCap cap S`. -/
theorem max_flow_le_min_cut {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℕ) (s t : V) (f : V → V → ℤ) (hf : IsFlow cap s t f)
    (S : Finset V) (hs : s ∈ S) (ht : t ∉ S) :
    flowVal f s = ∑ u ∈ S, ∑ v ∈ Sᶜ, f u v ∧
    flowVal f s ≤ cutCap cap S := by
  rcases hf with ⟨hskew, hcap, hcons⟩
  have htot : ∑ u ∈ S, ∑ v : V, f u v = flowVal f s := by
    rw [← Finset.add_sum_erase S (fun u => ∑ v : V, f u v) hs]
    have hrest : ∑ u ∈ S.erase s, ∑ v : V, f u v = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have hu_ne_s : u ≠ s := (Finset.mem_erase.mp hu).1
      have hu_S : u ∈ S := (Finset.mem_erase.mp hu).2
      have hu_ne_t : u ≠ t := fun h => ht (h ▸ hu_S)
      exact hcons u hu_ne_s hu_ne_t
    rw [hrest, add_zero]
    rfl
  have hsplit : ∑ u ∈ S, ∑ v : V, f u v =
      (∑ u ∈ S, ∑ v ∈ S, f u v) + (∑ u ∈ S, ∑ v ∈ Sᶜ, f u v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl S]
  have hcut_eq : flowVal f s = ∑ u ∈ S, ∑ v ∈ Sᶜ, f u v := by
    rw [← htot, hsplit, skew_sum_eq_zero f hskew S, zero_add]
  refine ⟨hcut_eq, ?_⟩
  rw [hcut_eq]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hcap u v

/-- Residual directed edge: `f u v < cap u v`. -/
def ResAdj {V : Type*} (cap : V → V → ℕ) (f : V → V → ℤ) (u v : V) : Prop :=
  f u v < (cap u v : ℤ)

/-- Directed path in a relation `R` as a list of vertices. -/
private def IsRelPath {V : Type*} (R : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => R u v ∧ IsRelPath R (v :: rest)

private lemma exists_path_of_reflTransGen {V : Type*} {R : V → V → Prop} {a b : V}
    (h : Relation.ReflTransGen R a b) :
    ∃ p : List V, p.head? = some a ∧ p.getLast? = some b ∧ IsRelPath R p := by
  induction h with
  | refl => exact ⟨[a], rfl, rfl, trivial⟩
  | @tail y z _ hyz ih =>
    rcases ih with ⟨p, hhead, hlast, hpath⟩
    refine ⟨p ++ [z], ?_, ?_, ?_⟩
    · cases p with
      | nil => simp at hhead
      | cons x xs => simpa using hhead
    · simp
    · clear hhead
      induction p with
      | nil => simp at hlast
      | cons x xs ihp =>
        cases xs with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst hlast
          exact ⟨hyz, trivial⟩
        | cons x2 xs2 =>
          simp only [List.cons_append, IsRelPath] at hpath ⊢
          have hlast' : (x2 :: xs2).getLast? = some y := by simpa using hlast
          exact ⟨hpath.1, ihp hlast' hpath.2⟩

private lemma exists_nodup_path {V : Type*} [DecidableEq V] {R : V → V → Prop} {a b : V} :
    ∀ n : ℕ, ∀ p : List V, p.length = n → p.head? = some a → p.getLast? = some b → IsRelPath R p →
      ∃ q : List V, q.Nodup ∧ q.head? = some a ∧ q.getLast? = some b ∧ IsRelPath R q := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hlen hhead hlast hpath
    by_cases hnd : p.Nodup
    · exact ⟨p, hnd, hhead, hlast, hpath⟩
    · -- p has a repeated element: write p = l1 ++ x :: l2 ++ x :: l3 and shortcut to l1 ++ x :: l3!
      have hdup : ∃ (l₁ l₂ l₃ : List V) (x : V), p = l₁ ++ x :: (l₂ ++ x :: l₃) := by
        clear hlen hhead hlast hpath ih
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
      have hp'_len : p'.length < n := by
        rw [← hlen, hp_eq]
        simp [p']
      have hp'_head : p'.head? = some a := by
        cases l₁ with
        | nil =>
          simp only [List.nil_append] at hp_eq
          rw [hp_eq] at hhead
          simpa [p'] using hhead
        | cons h t =>
          rw [hp_eq] at hhead
          simpa [p'] using hhead
      have hp'_last : p'.getLast? = some b := by
        rw [hp_eq] at hlast
        have h1 : (l₁ ++ x :: (l₂ ++ x :: l₃)).getLast? = (x :: l₃).getLast? := by
          have hassoc : l₁ ++ x :: (l₂ ++ x :: l₃) = (l₁ ++ x :: l₂) ++ (x :: l₃) := by simp
          rw [hassoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x l₃)]
        have h2 : p'.getLast? = (x :: l₃).getLast? :=
          List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil x l₃)
        rw [h2, ← h1, hlast]
      have hp'_path : IsRelPath R p' := by
        rw [hp_eq] at hpath
        -- Split IsRelPath across l₁ ++ x :: l₂ ++ x :: l₃
        have h_right : ∀ (u : List V) (v : List V), IsRelPath R (u ++ v) → IsRelPath R v := by
          intro u v
          induction u with
          | nil => intro h; exact h
          | cons c cs ihu =>
            intro h
            cases hcs : cs ++ v with
            | nil =>
              have hv : v = [] := (List.append_eq_nil_iff.mp hcs).2
              subst hv; trivial
            | cons d ds =>
              rw [List.cons_append, hcs] at h
              exact ihu (hcs ▸ h.2)
        have h_x_l3 : IsRelPath R (x :: l₃) :=
          h_right (l₁ ++ x :: l₂) (x :: l₃) (by simpa [List.append_assoc] using hpath)
        -- Reattach l₁ onto x :: l₃ using the link from last of l₁ to x
        clear hp'_len hp'_head hp'_last hhead hlast hlen hnd hp_eq ih
        induction l₁ with
        | nil => exact h_x_l3
        | cons c cs ihl =>
          cases cs with
          | nil =>
            simp only [List.cons_append, List.nil_append, IsRelPath] at hpath ⊢
            exact ⟨hpath.1, h_x_l3⟩
          | cons d ds =>
            simp only [List.cons_append, IsRelPath] at hpath ⊢
            exact ⟨hpath.1, ihl hpath.2⟩
      exact ih p'.length hp'_len p' rfl hp'_head hp'_last hp'_path

/-- Edge indicator along a vertex list `p`: `1` if `(u, v)` is a forward consecutive edge,
    `-1` if `(v, u)` is a forward consecutive edge, `0` otherwise. -/
private def pathDelta {V : Type*} [DecidableEq V] : List V → V → V → ℤ
  | [], _, _ => 0
  | [_], _, _ => 0
  | a :: b :: rest, u, v =>
      ((if u = a ∧ v = b then (1 : ℤ) else 0) - (if u = b ∧ v = a then (1 : ℤ) else 0)) +
      pathDelta (b :: rest) u v

private lemma pathDelta_skew {V : Type*} [DecidableEq V] (p : List V) (u v : V) :
    pathDelta p u v = -pathDelta p v u := by
  induction p with
  | nil => simp [pathDelta]
  | cons a rest ih =>
    cases rest with
    | nil => simp [pathDelta]
    | cons b bs =>
      simp only [pathDelta, ih]
      have h1 : (v = b ∧ u = a) ↔ (u = a ∧ v = b) := and_comm
      have h2 : (v = a ∧ u = b) ↔ (u = b ∧ v = a) := and_comm
      simp only [h1, h2]
      ring

private lemma pathDelta_sum_row {V : Type*} [Fintype V] [DecidableEq V]
    (p : List V) (hnd : p.Nodup) (a b : V) (hhead : p.head? = some a) (hlast : p.getLast? = some b) (u : V) :
    ∑ v : V, pathDelta p u v = (if u = a then (1 : ℤ) else 0) - (if u = b then (1 : ℤ) else 0) := by
  induction p generalizing a with
  | nil => simp at hhead
  | cons x xs ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [pathDelta]
    | cons y ys =>
      have hnd_tail : (y :: ys).Nodup := (List.nodup_cons.mp hnd).2
      have hxy : x ≠ y := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
      have hlast' : (y :: ys).getLast? = some b := by simpa using hlast
      have hih := ih hnd_tail y rfl hlast'
      simp only [pathDelta, Finset.sum_add_distrib, hih]
      have hedge : (∑ v : V, ((if u = x ∧ v = y then (1 : ℤ) else 0) - (if u = y ∧ v = x then (1 : ℤ) else 0))) =
          (if u = x then (1 : ℤ) else 0) - (if u = y then (1 : ℤ) else 0) := by
        rw [Finset.sum_sub_distrib]
        have hs1 : (∑ v : V, if u = x ∧ v = y then (1 : ℤ) else 0) = if u = x then 1 else 0 := by
          by_cases hux : u = x <;> simp [hux]
        have hs2 : (∑ v : V, if u = y ∧ v = x then (1 : ℤ) else 0) = if u = y then 1 else 0 := by
          by_cases huy : u = y <;> simp [huy]
        rw [hs1, hs2]
      rw [hedge]
      ring

private lemma pathDelta_le_one_of_nodup {V : Type*} [DecidableEq V]
    (p : List V) (hnd : p.Nodup) (u v : V) :
    (pathDelta p u v ≤ 1) ∧ (pathDelta p u v = 1 → ∀ R : V → V → Prop, IsRelPath R p → R u v) := by
  induction p with
  | nil => simp [pathDelta]
  | cons a rest ih =>
    cases rest with
    | nil => simp [pathDelta]
    | cons b bs =>
      have hnd_tail : (b :: bs).Nodup := (List.nodup_cons.mp hnd).2
      have ha_not_in : a ∉ b :: bs := (List.nodup_cons.mp hnd).1
      have hab : a ≠ b := fun h => ha_not_in (h ▸ List.mem_cons_self)
      have htail_zero_if_a : ∀ x y : V, (x = a ∨ y = a) → pathDelta (b :: bs) x y = 0 := by
        clear ih
        intro x y hxy
        have hgen : ∀ l : List V, a ∉ l → pathDelta l x y = 0 := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons c cs ihl =>
            intro hnot
            cases cs with
            | nil => rfl
            | cons d ds =>
              simp only [pathDelta]
              have hc : c ≠ a := fun h => hnot (h ▸ List.mem_cons_self)
              have hd : d ≠ a := fun h => hnot (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
              have hnot' : a ∉ d :: ds := fun h => hnot (List.mem_cons_of_mem _ h)
              have h1 : ¬ (x = c ∧ y = d) := by rintro ⟨rfl, rfl⟩; rcases hxy with rfl | rfl <;> contradiction
              have h2 : ¬ (x = d ∧ y = c) := by rintro ⟨rfl, rfl⟩; rcases hxy with rfl | rfl <;> contradiction
              simp only [h1, h2, ↓reduceIte, sub_self, zero_add]
              exact ihl hnot'
        exact hgen (b :: bs) ha_not_in
      obtain ⟨ih_le, ih_rel⟩ := ih hnd_tail
      simp only [pathDelta]
      by_cases h1 : u = a ∧ v = b
      · rcases h1 with ⟨rfl, rfl⟩
        have h0 := htail_zero_if_a u v (Or.inl rfl)
        have h2 : ¬ (u = v ∧ v = u) := fun h => hab h.1
        simp only [h0, h2, ↓reduceIte, sub_zero, add_zero]
        exact ⟨le_rfl, fun _ _ hp => hp.1⟩
      · by_cases h2 : u = b ∧ v = a
        · rcases h2 with ⟨rfl, rfl⟩
          have h0 := htail_zero_if_a u v (Or.inr rfl)
          simp only [h1, h0, ↓reduceIte, zero_sub, add_zero]
          exact ⟨by norm_num, fun h => absurd h (by norm_num)⟩
        · simp only [h1, h2, ↓reduceIte, sub_self, zero_add]
          exact ⟨ih_le, fun heq R hp => ih_rel heq R hp.2⟩

/-- **Ford-Fulkerson Residual Dichotomy**:
    For any valid integer flow `f`, either the residual-reachable set `R` is an `s-t` cut achieving
    `flowVal f s = cutCap cap R`, OR there exists a valid integer flow `f'` with
    `flowVal f' s = flowVal f s + 1`. -/
theorem augment_or_min_cut {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℕ) (s t : V) (hst : s ≠ t) (f : V → V → ℤ) (hf : IsFlow cap s t f) :
    (∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ flowVal f s = cutCap cap S) ∨
    (∃ f' : V → V → ℤ, IsFlow cap s t f' ∧ flowVal f' s = flowVal f s + 1) := by
  classical
  let R : Finset V := Finset.univ.filter (fun v => Relation.ReflTransGen (ResAdj cap f) s v)
  by_cases htR : t ∈ R
  · right
    have hreach : Relation.ReflTransGen (ResAdj cap f) s t := (Finset.mem_filter.mp htR).2
    obtain ⟨p0, hhead0, hlast0, hpath0⟩ := exists_path_of_reflTransGen hreach
    obtain ⟨p, hnd, hhead, hlast, hpath⟩ := exists_nodup_path p0.length p0 rfl hhead0 hlast0 hpath0
    let f' : V → V → ℤ := fun u v => f u v + pathDelta p u v
    refine ⟨f', ⟨?_, ?_, ?_⟩, ?_⟩
    · intro u v
      dsimp only [f']
      rw [hf.1 u v, pathDelta_skew p u v]
      ring
    · intro u v
      dsimp only [f']
      obtain ⟨hle1, hrel⟩ := pathDelta_le_one_of_nodup p hnd u v
      by_cases h1 : pathDelta p u v = 1
      · have hres : f u v < (cap u v : ℤ) := hrel h1 (ResAdj cap f) hpath
        omega
      · have hle0 : pathDelta p u v ≤ 0 := by omega
        linarith [hf.2.1 u v]
    · intro u hus hut
      dsimp only [f']
      rw [Finset.sum_add_distrib, hf.2.2 u hus hut, zero_add]
      rw [pathDelta_sum_row p hnd s t hhead hlast u]
      simp [hus, hut]
    · dsimp only [flowVal, f']
      rw [Finset.sum_add_distrib, pathDelta_sum_row p hnd s t hhead hlast s]
      simp [hst]
  · left
    have hsR : s ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ s, Relation.ReflTransGen.refl⟩
    refine ⟨R, hsR, htR, ?_⟩
    rw [(max_flow_le_min_cut cap s t f hf R hsR htR).1]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    have hu_reach : Relation.ReflTransGen (ResAdj cap f) s u := (Finset.mem_filter.mp hu).2
    have hv_not_reach : ¬ Relation.ReflTransGen (ResAdj cap f) s v := by
      intro hr
      exact Finset.mem_compl.mp hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hr⟩)
    have hnot_res : ¬ ResAdj cap f u v := fun hadj =>
      hv_not_reach (Relation.ReflTransGen.tail hu_reach hadj)
    have hle : f u v ≤ (cap u v : ℤ) := hf.2.1 u v
    unfold ResAdj at hnot_res
    omega

/-- **Ford-Fulkerson Max-Flow Min-Cut & Integrality Theorem (1956)**:
    For every finite network with nonnegative integer capacities `cap : V → V → ℕ` and `s ≠ t`,
    there exist an integer flow `f` and an `s-t` cut `S` achieving exact equality
    `flowVal f s = cutCap cap S`, optimal over all valid flows and all `s-t` cuts. -/
theorem ford_fulkerson_max_flow_min_cut {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℕ) (s t : V) (hst : s ≠ t) :
    ∃ (f : V → V → ℤ) (S : Finset V),
      IsFlow cap s t f ∧ s ∈ S ∧ t ∉ S ∧
      flowVal f s = cutCap cap S ∧
      (∀ f' : V → V → ℤ, IsFlow cap s t f' → flowVal f' s ≤ flowVal f s) ∧
      (∀ S' : Finset V, s ∈ S' → t ∉ S' → cutCap cap S ≤ cutCap cap S') := by
  let S0 : Finset V := {s}
  have hs0 : s ∈ S0 := Finset.mem_singleton_self s
  have ht0 : t ∉ S0 := fun h => hst (Finset.mem_singleton.mp h).symm
  have hstep : ∀ k : ℕ, ∀ f : V → V → ℤ, IsFlow cap s t f →
      (cutCap cap S0 - flowVal f s).toNat = k →
      ∃ (f_opt : V → V → ℤ) (S : Finset V),
        IsFlow cap s t f_opt ∧ s ∈ S ∧ t ∉ S ∧ flowVal f_opt s = cutCap cap S := by
    intro k
    induction k with
    | zero =>
      intro f hf hk0
      have hle := (max_flow_le_min_cut cap s t f hf S0 hs0 ht0).2
      have heq : flowVal f s = cutCap cap S0 := by omega
      exact ⟨f, S0, hf, hs0, ht0, heq⟩
    | succ k ih =>
      intro f hf hks
      rcases augment_or_min_cut cap s t hst f hf with ⟨S, hsS, htS, heq⟩ | ⟨f', hf', hinc⟩
      · exact ⟨f, S, hf, hsS, htS, heq⟩
      · have hle' := (max_flow_le_min_cut cap s t f' hf' S0 hs0 ht0).2
        have hgap : (cutCap cap S0 - flowVal f' s).toNat = k := by omega
        exact ih f' hf' hgap
  let f0 : V → V → ℤ := fun _ _ => 0
  have hf0 : IsFlow cap s t f0 := ⟨fun _ _ => by simp [f0], fun u v => by simp [f0], fun _ _ _ => by simp [f0]⟩
  obtain ⟨f, S, hf, hsS, htS, heq⟩ := hstep _ f0 hf0 rfl
  refine ⟨f, S, hf, hsS, htS, heq, ?_, ?_⟩
  · intro f' hf'
    rw [heq]
    exact (max_flow_le_min_cut cap s t f' hf' S hsS htS).2
  · intro S' hs' ht'
    rw [← heq]
    exact (max_flow_le_min_cut cap s t f hf S' hs' ht').2

end MaxFlowMinCut
