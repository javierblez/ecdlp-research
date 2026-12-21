import Mathlib

/-!
# Vizing's Edge-Coloring Theorem (1964): `χ'(G) ≤ Δ(G) + 1`

We formalize **Vizing's Theorem (1964)** 100% from scratch in standalone Lean 4 + Mathlib:
every finite simple graph `G` with maximum vertex degree at most `Δ` admits a proper edge
coloring using at most `Δ + 1` colors (`Fin (Δ + 1)`), together with the matching degree
lower bound `Δ(G) ≤ χ'(G)` (establishing `Δ(G) ≤ χ'(G) ≤ Δ(G) + 1` for all finite simple graphs).

## Architecture (Zero `sorry`, Zero Custom Axioms)
1. **Simple Graph & Proper Partial Edge Coloring**:
   Edges are represented as a finset `E : Finset (Sym2 V)` containing no diagonal elements (no loops).
   A coloring `col : Sym2 V → Option (Fin (Δ + 1))` is proper on `E` if its support is exactly `E`
   and no vertex has two distinct incident edges of the same color.
2. **Degree `≤ 2` Kempe Subgraph & Three-Endpoints-Impossible Lemma** (`not_three_deg_le_one`):
   In the `(α, β)`-colored Kempe subgraph, every vertex has degree `≤ 2` and any vertex missing
   either `α` or `β` has degree `≤ 1`. We prove by pure structural induction on nodup chains that
   any two simple paths from a degree-`≤ 1` vertex are prefix-comparable, hence NO connected
   component can contain three distinct vertices of degree `≤ 1`.
3. **Kempe Component Color-Swap Lemma** (`swapKempe_proper`):
   Swapping `α ↔ β` on all edges inside a connected component `comp(v)` of the `(α, β)`-subgraph
   preserves properness, leaves all edges outside `comp(v)` unchanged, leaves missing colors
   outside `{α, β}` unchanged everywhere, and flips missing `β` at `v` into missing `α` at `v`.
4. **Vizing Fans & Recursive Fan Shifting** (`extend_from_fan`):
   A Vizing fan around `x` starting at uncolored `s(x, y₀)` is a nodup list `[y₀, ..., y_k]`
   such that each `col s(x, y_{i+1}) = some c_i` with `c_i` missing at `y_i`. By structural
   induction on `L` using single-edge head rotation (`rotate_fan_head`), any Vizing fan whose
   last vertex `y_k` shares a missing color `β` with `x` immediately extends `col` to `insert s(x, y₀) F'`.
5. **Vizing's Theorem (1964)** (`vizing_edge_coloring_theorem`) & **Lower Bound** (`edge_coloring_lower_bound`):
   Taking a maximal Vizing fan `L` and a missing color `β` at `y_k`, if `β` is not missing at `x`,
   then `col s(x, y_j) = some β` for some `1 ≤ j < k`. Picking `α` missing at `x`, the
   Three-Endpoints-Impossible Lemma separates either `y_{j-1}` or `y_k` from `x` (and in the latter
   case also from `y_{j-1}`), so swapping `α ↔ β` on that component reduces directly to `extend_from_fan`.
-/

namespace VizingTheorem

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Degree of vertex `v` in a simple edge set `E : Finset (Sym2 V)`. -/
def deg (E : Finset (Sym2 V)) (v : V) : ℕ :=
  (Finset.univ.filter fun w : V => s(v, w) ∈ E).card

/-- A proper partial edge coloring of `E` using colors in `Fin k`. -/
structure IsProper (k : ℕ) (E : Finset (Sym2 V)) (col : Sym2 V → Option (Fin k)) : Prop where
  hdom : ∀ e : Sym2 V, (col e).isSome ↔ e ∈ E
  hprop : ∀ x y₁ y₂ : V, ∀ c : Fin k,
    col s(x, y₁) = some c → col s(x, y₂) = some c → y₁ = y₂

/-- Color `c` is missing (unused on all incident edges) at vertex `v`. -/
def Missing {k : ℕ} (col : Sym2 V → Option (Fin k)) (v : V) (c : Fin k) : Prop :=
  ∀ w : V, col s(v, w) ≠ some c

omit [Fintype V] [DecidableEq V] in
private lemma ne_of_col_some {k : ℕ} {E : Finset (Sym2 V)} (hnd : ∀ e ∈ E, ¬ e.IsDiag)
    {col : Sym2 V → Option (Fin k)} (hcol : IsProper k E col)
    {u v : V} {c : Fin k} (h : col s(u, v) = some c) : u ≠ v := by
  have he : s(u, v) ∈ E := (hcol.hdom s(u, v)).mp (by simp [h])
  have hnot := hnd s(u, v) he
  rwa [Sym2.mk_isDiag_iff] at hnot

/-- Every vertex of degree `≤ Δ` in a `(Δ + 1)`-edge-colored graph has a missing color. -/
private lemma exists_missing {Δ : ℕ} {E : Finset (Sym2 V)}
    {col : Sym2 V → Option (Fin (Δ + 1))} (hcol : IsProper (Δ + 1) E col)
    {v : V} (hdeg : deg E v ≤ Δ) :
    ∃ c : Fin (Δ + 1), Missing col v c := by
  let nbrs := Finset.univ.filter fun w : V => s(v, w) ∈ E
  let used := nbrs.image fun w : V => (col s(v, w)).getD ⟨0, Nat.succ_pos Δ⟩
  have hcard : used.card < (Finset.univ : Finset (Fin (Δ + 1))).card := by
    calc
      used.card ≤ nbrs.card := Finset.card_image_le
      _ = deg E v := rfl
      _ ≤ Δ := hdeg
      _ < Δ + 1 := Nat.lt_succ_self Δ
      _ = (Finset.univ : Finset (Fin (Δ + 1))).card := by simp
  obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨c, fun w hw => hc_not ?_⟩
  have he : s(v, w) ∈ E := (hcol.hdom s(v, w)).mp (by simp [hw])
  refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, he⟩, ?_⟩
  simp [hw]

/-! ### Part 1: Degree `≤ 2` Kempe Subgraph & Three-Endpoints-Impossible Lemma -/

/-- Adjacency in the `(α, β)`-colored Kempe subgraph. -/
def KempeAdj {k : ℕ} (col : Sym2 V → Option (Fin k)) (α β : Fin k) (u v : V) : Prop :=
  u ≠ v ∧ (col s(u, v) = some α ∨ col s(u, v) = some β)

/-- Reachability in the `(α, β)`-colored Kempe subgraph. -/
def KempeReach {k : ℕ} (col : Sym2 V → Option (Fin k)) (α β : Fin k) (u v : V) : Prop :=
  Relation.ReflTransGen (KempeAdj col α β) u v

omit [Fintype V] [DecidableEq V] in
private lemma kempeAdj_symm {k : ℕ} {col : Sym2 V → Option (Fin k)} {α β : Fin k} {u v : V}
    (h : KempeAdj col α β u v) : KempeAdj col α β v u := by
  refine ⟨h.1.symm, ?_⟩
  rw [Sym2.eq_swap]
  exact h.2

omit [Fintype V] [DecidableEq V] in
private lemma kempeReach_symm {k : ℕ} {col : Sym2 V → Option (Fin k)} {α β : Fin k} {u v : V}
    (h : KempeReach col α β u v) : KempeReach col α β v u :=
  h.head_induction_on .refl fun hab _ ih => ih.tail (kempeAdj_symm hab)

omit [Fintype V] [DecidableEq V] in
private lemma kempeAdj_deg_le_two {k : ℕ} {E : Finset (Sym2 V)}
    {col : Sym2 V → Option (Fin k)} (hcol : IsProper k E col) {α β : Fin k}
    {u w₁ w₂ w₃ : V}
    (h1 : KempeAdj col α β u w₁) (h2 : KempeAdj col α β u w₂) (h3 : KempeAdj col α β u w₃) :
    w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃ := by
  rcases h1.2 with h1a | h1b <;> rcases h2.2 with h2a | h2b <;> rcases h3.2 with h3a | h3b
  · exact Or.inl (hcol.hprop u w₁ w₂ α h1a h2a)
  · exact Or.inl (hcol.hprop u w₁ w₂ α h1a h2a)
  · exact Or.inr (Or.inl (hcol.hprop u w₁ w₃ α h1a h3a))
  · exact Or.inr (Or.inr (hcol.hprop u w₂ w₃ β h2b h3b))
  · exact Or.inr (Or.inr (hcol.hprop u w₂ w₃ α h2a h3a))
  · exact Or.inr (Or.inl (hcol.hprop u w₁ w₃ β h1b h3b))
  · exact Or.inl (hcol.hprop u w₁ w₂ β h1b h2b)
  · exact Or.inl (hcol.hprop u w₁ w₂ β h1b h2b)

omit [Fintype V] [DecidableEq V] in
private lemma kempeAdj_deg_le_one_of_missing {k : ℕ} {E : Finset (Sym2 V)}
    {col : Sym2 V → Option (Fin k)} (hcol : IsProper k E col) {α β : Fin k} {u : V}
    (hmiss : Missing col u α ∨ Missing col u β)
    {w₁ w₂ : V} (h1 : KempeAdj col α β u w₁) (h2 : KempeAdj col α β u w₂) :
    w₁ = w₂ := by
  rcases hmiss with hma | hmb
  · have h1b : col s(u, w₁) = some β := h1.2.resolve_left (hma w₁)
    have h2b : col s(u, w₂) = some β := h2.2.resolve_left (hma w₂)
    exact hcol.hprop u w₁ w₂ β h1b h2b
  · have h1a : col s(u, w₁) = some α := h1.2.resolve_right (hmb w₁)
    have h2a : col s(u, w₂) = some α := h2.2.resolve_right (hmb w₂)
    exact hcol.hprop u w₁ w₂ α h1a h2a

/-- Inductive adjacency chain along a binary relation `R`. -/
inductive AdjChain (R : V → V → Prop) : List V → Prop
  | nil : AdjChain R []
  | single (x : V) : AdjChain R [x]
  | cons {x y : V} {l : List V} : R x y → AdjChain R (y :: l) → AdjChain R (x :: y :: l)

omit [Fintype V] [DecidableEq V] in
private lemma adjChain_of_append_right {R : V → V → Prop} {p q : List V}
    (h : AdjChain R (p ++ q)) : AdjChain R q := by
  induction p with
  | nil => simpa using h
  | cons a p ih =>
    cases p with
    | nil =>
      cases q with
      | nil => exact .nil
      | cons b q' =>
        cases h with
        | cons _ htl => exact htl
    | cons b p' =>
      cases h with
      | cons _ htl => exact ih htl

omit [Fintype V] [DecidableEq V] in
private lemma adjChain_of_append_left {R : V → V → Prop} {p q : List V}
    (h : AdjChain R (p ++ q)) : AdjChain R p := by
  induction p with
  | nil => exact .nil
  | cons a p ih =>
    cases p with
    | nil => exact .single a
    | cons b p' =>
      cases h with
      | cons hab htl => exact .cons hab (ih htl)

omit [Fintype V] [DecidableEq V] in
private lemma adjChain_last_head_of_append {R : V → V → Prop} {p : List V} {w : V} {q : List V}
    (h : AdjChain R (p ++ w :: q)) {u : V} (hlast : p.getLast? = some u) : R u w := by
  induction p with
  | nil => simp at hlast
  | cons a p ih =>
    cases p with
    | nil =>
      simp at hlast
      subst hlast
      cases h with
      | cons haw _ => exact haw
    | cons b p' =>
      cases h with
      | cons _ htl =>
        have hlast' : (b :: p').getLast? = some u := by simpa using hlast
        exact ih htl hlast'

omit [Fintype V] in
private lemma adjChain_prev_of_two_le {R : V → V → Prop} {l : List V} (h : AdjChain R l)
    {a b : V} (hhead : l.head? = some a) (hlast : l.getLast? = some b) (hne : a ≠ b) :
    ∃ p ∈ l, R p b := by
  induction h generalizing a with
  | nil => simp at hhead
  | single x =>
    simp at hhead hlast
    exact (hne (hhead.symm.trans hlast)).elim
  | @cons x y t hxy htl ih =>
    cases t with
    | nil =>
      simp at hhead hlast
      subst hhead; subst hlast
      exact ⟨x, by simp, hxy⟩
    | cons z t' =>
      have hlast' : (y :: z :: t').getLast? = some b := by simpa using hlast
      by_cases hyb : y = b
      · subst hyb
        exact ⟨x, by simp, hxy⟩
      · obtain ⟨p, hp, hpb⟩ := ih rfl hlast' hyb
        exact ⟨p, List.mem_cons_of_mem x hp, hpb⟩

omit [Fintype V] in
/-- Every reachable pair in a graph admits a simple (nodup) `AdjChain`. -/
private lemma reachable_exists_nodup_chain {R : V → V → Prop} {u v : V}
    (hreach : Relation.ReflTransGen R u v) :
    ∃ l : List V, l.Nodup ∧ AdjChain R l ∧ l.head? = some u ∧ l.getLast? = some v := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨[v], List.nodup_singleton v, .single v, rfl, rfl⟩
  | @head x y hxy _ ih =>
    obtain ⟨l, hnodup, hch, hhead, hlast⟩ := ih
    cases l with
    | nil => simp at hhead
    | cons y' t =>
      simp at hhead
      subst y'
      by_cases hmem : x ∈ y :: t
      · obtain ⟨p, q, hpq⟩ := List.append_of_mem hmem
        have hnodup' : (x :: q).Nodup := by
          rw [hpq] at hnodup
          exact (List.nodup_append.mp hnodup).2.1
        have hch' : AdjChain R (x :: q) := by
          rw [hpq] at hch
          exact adjChain_of_append_right hch
        have hlast' : (x :: q).getLast? = some v := by
          rw [hpq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x q)] at hlast
          exact hlast
        exact ⟨x :: q, hnodup', hch', rfl, hlast'⟩
      · refine ⟨x :: y :: t, List.nodup_cons.mpr ⟨hmem, hnodup⟩, .cons hxy hch, rfl, ?_⟩
        simpa using hlast

omit [Fintype V] [DecidableEq V] in
private lemma nodup_chain_two_prefix {R : V → V → Prop}
    (hsym : ∀ {a b}, R a b → R b a)
    (hdeg2 : ∀ u w₁ w₂ w₃, R u w₁ → R u w₂ → R u w₃ → w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {x y : V} {t₁ t₂ : List V}
    (hnd1 : (x :: y :: t₁).Nodup) (hnd2 : (x :: y :: t₂).Nodup)
    (hch1 : AdjChain R (x :: y :: t₁)) (hch2 : AdjChain R (x :: y :: t₂)) :
    t₁ <+: t₂ ∨ t₂ <+: t₁ := by
  induction t₁ generalizing x y t₂ with
  | nil => exact Or.inl (List.nil_prefix)
  | cons z₁ r₁ ih =>
    cases t₂ with
    | nil => exact Or.inr (List.nil_prefix)
    | cons z₂ r₂ =>
      cases hch1 with
      | cons hxy hch1' =>
        cases hch1' with
        | cons hyz1 hch1'' =>
          cases hch2 with
          | cons _ hch2' =>
            cases hch2' with
            | cons hyz2 hch2'' =>
              have hxz1 : x ≠ z₁ := by
                have := (List.nodup_cons.mp hnd1).1
                intro heq; subst heq; exact this (by simp)
              have hxz2 : x ≠ z₂ := by
                have := (List.nodup_cons.mp hnd2).1
                intro heq; subst heq; exact this (by simp)
              have hz : z₁ = z₂ := by
                rcases hdeg2 y x z₁ z₂ (hsym hxy) hyz1 hyz2 with h | h | h
                · exact (hxz1 h).elim
                · exact (hxz2 h).elim
                · exact h
              subst hz
              have hnd1' : (y :: z₁ :: r₁).Nodup := (List.nodup_cons.mp hnd1).2
              have hnd2' : (y :: z₁ :: r₂).Nodup := (List.nodup_cons.mp hnd2).2
              rcases ih hnd1' hnd2' (.cons hyz1 hch1'') (.cons hyz2 hch2'') with hpre | hpre
              · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩)
              · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩)

/-- **Three-Endpoints-Impossible Lemma** (proved 100% from scratch):
    In a symmetric graph of max degree `≤ 2`, NO connected component can contain three
    pairwise distinct vertices `a, b, c` each having degree `≤ 1`. -/
theorem not_three_deg_le_one {R : V → V → Prop}
    (hsym : ∀ {u v}, R u v → R v u)
    (hdeg2 : ∀ u w₁ w₂ w₃, R u w₁ → R u w₂ → R u w₃ → w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha1 : ∀ w₁ w₂, R a w₁ → R a w₂ → w₁ = w₂)
    (hb1 : ∀ w₁ w₂, R b w₁ → R b w₂ → w₁ = w₂)
    (hc1 : ∀ w₁ w₂, R c w₁ → R c w₂ → w₁ = w₂)
    (hrab : Relation.ReflTransGen R a b) (hrac : Relation.ReflTransGen R a c) :
    False := by
  obtain ⟨l₁, hnd1, hch1, hh1, hl1⟩ := reachable_exists_nodup_chain hrab
  obtain ⟨l₂, hnd2, hch2, hh2, hl2⟩ := reachable_exists_nodup_chain hrac
  cases l₁ with
  | nil => simp at hh1
  | cons a1 t₁ =>
    simp at hh1; subst a1
    cases l₂ with
    | nil => simp at hh2
    | cons a2 t₂ =>
      simp at hh2; subst a2
      have hpre : (a :: t₁) <+: (a :: t₂) ∨ (a :: t₂) <+: (a :: t₁) := by
        cases t₁ with
        | nil => exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
        | cons y₁ r₁ =>
          cases t₂ with
          | nil => exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
          | cons y₂ r₂ =>
            have hay1 : R a y₁ := by cases hch1 with | cons h _ => exact h
            have hay2 : R a y₂ := by cases hch2 with | cons h _ => exact h
            have hy : y₁ = y₂ := ha1 y₁ y₂ hay1 hay2
            subst hy
            rcases nodup_chain_two_prefix hsym hdeg2 hnd1 hnd2 hch1 hch2 with h | h
            · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, List.cons_prefix_cons.mpr ⟨rfl, h⟩⟩)
            · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, List.cons_prefix_cons.mpr ⟨rfl, h⟩⟩)
      have hcontra : ∀ {p q : List V} {u v : V},
          u ≠ v → a ≠ u →
          (∀ w₁ w₂, R u w₁ → R u w₂ → w₁ = w₂) →
          p.Nodup → q.Nodup → AdjChain R p → AdjChain R q →
          p.head? = some a → p.getLast? = some u → q.getLast? = some v →
          p <+: q → False := by
        intro p q u v huv hau hu1 _ hqnd hpch hqch hph hpl hql ⟨s, hs⟩
        cases s with
        | nil =>
          rw [List.append_nil] at hs
          rw [← hs, hpl] at hql
          exact huv (Option.some.inj hql)
        | cons w s' =>
          obtain ⟨prev, hprev_mem, hprev_u⟩ := adjChain_prev_of_two_le hpch hph hpl hau
          have huw : R u w := by
            rw [← hs] at hqch
            exact adjChain_last_head_of_append hqch hpl
          have hw_not_mem : w ∉ p := by
            rw [← hs] at hqnd
            intro hmp
            exact (List.nodup_append.mp hqnd).2.2 w hmp w (by simp) rfl
          have hne_pw : prev ≠ w := fun heq => hw_not_mem (heq ▸ hprev_mem)
          exact hne_pw (hu1 prev w (hsym hprev_u) huw)
      rcases hpre with h12 | h21
      · exact hcontra hbc hab hb1 hnd1 hnd2 hch1 hch2 rfl hl1 hl2 h12
      · exact hcontra hbc.symm hac hc1 hnd2 hnd1 hch2 hch1 rfl hl2 hl1 h21

/-! ### Part 2: Kempe Component Color Swap -/

/-- Swap `α` and `β` inside an `Option (Fin k)`. -/
def swapOpt {k : ℕ} (α β : Fin k) : Option (Fin k) → Option (Fin k)
  | none => none
  | some c => if c = α then some β else if c = β then some α else some c

private lemma swapOpt_isSome {k : ℕ} (α β : Fin k) (o : Option (Fin k)) :
    (swapOpt α β o).isSome = o.isSome := by
  cases o with
  | none => rfl
  | some c =>
    dsimp only [swapOpt]
    split_ifs <;> rfl

/-- Swap colors `α ↔ β` on every edge whose endpoints lie in the `(α, β)`-component of `v`. -/
noncomputable def swapKempe {k : ℕ} (col : Sym2 V → Option (Fin k)) (α β : Fin k) (v : V)
    (e : Sym2 V) : Option (Fin k) :=
  open Classical in
  if ∃ u : V, u ∈ e ∧ KempeReach col α β v u then swapOpt α β (col e) else col e

omit [Fintype V] [DecidableEq V] in
/-- Helper: if an edge `s(x, y)` has color `α` or `β` (with `x ≠ y`), then `x` and `y` lie in the
    same `(α, β)`-component, so the swap predicate agrees at `x`, `y`, and `s(x, y)`. -/
private lemma kempeReach_edge_iff {k : ℕ} {E : Finset (Sym2 V)} (hnd : ∀ e ∈ E, ¬ e.IsDiag)
    {col : Sym2 V → Option (Fin k)} (hcol : IsProper k E col) {α β : Fin k} {v x y : V}
    (hc : col s(x, y) = some α ∨ col s(x, y) = some β) :
    (KempeReach col α β v x ↔ KempeReach col α β v y) ∧
    ((∃ u : V, u ∈ s(x, y) ∧ KempeReach col α β v u) ↔ KempeReach col α β v x) := by
  have hxy : x ≠ y := by
    rcases hc with ha | hb
    · exact ne_of_col_some hnd hcol ha
    · exact ne_of_col_some hnd hcol hb
  have hadj : KempeAdj col α β x y := ⟨hxy, hc⟩
  have hiff : KempeReach col α β v x ↔ KempeReach col α β v y :=
    ⟨fun h => Relation.ReflTransGen.tail h hadj,
     fun h => Relation.ReflTransGen.tail h (kempeAdj_symm hadj)⟩
  refine ⟨hiff, ⟨?_, fun h => ⟨x, Sym2.mem_mk_left x y, h⟩⟩⟩
  rintro ⟨u, hu, hru⟩
  rcases Sym2.mem_iff.mp hu with rfl | rfl
  · exact hru
  · exact hiff.mpr hru

private lemma swapKempe_eq_of_not_reach {k : ℕ} {col : Sym2 V → Option (Fin k)} {α β : Fin k}
    {v x y : V} (hx : ¬ KempeReach col α β v x) (hy : ¬ KempeReach col α β v y) :
    swapKempe col α β v s(x, y) = col s(x, y) := by
  classical
  unfold swapKempe
  have hno : ¬ ∃ u : V, u ∈ s(x, y) ∧ KempeReach col α β v u := by
    rintro ⟨u, hu, hru⟩
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact hx hru
    · exact hy hru
  exact ite_eq_right_iff.mpr fun h => (hno h).elim

private lemma swapKempe_at_vertex_not_reach {k : ℕ} {E : Finset (Sym2 V)}
    (hnd : ∀ e ∈ E, ¬ e.IsDiag) {col : Sym2 V → Option (Fin k)} (hcol : IsProper k E col)
    {α β : Fin k} {v x : V} (hx : ¬ KempeReach col α β v x) (y : V) :
    swapKempe col α β v s(x, y) = col s(x, y) := by
  by_cases hab : col s(x, y) = some α ∨ col s(x, y) = some β
  · have hy : ¬ KempeReach col α β v y := fun h => hx ((kempeReach_edge_iff hnd hcol hab).1.mpr h)
    exact swapKempe_eq_of_not_reach hx hy
  · classical
    unfold swapKempe
    split_ifs
    · cases hc : col s(x, y) with
      | none => rfl
      | some c =>
        have hca : c ≠ α := fun h => hab (Or.inl (h ▸ hc))
        have hcb : c ≠ β := fun h => hab (Or.inr (h ▸ hc))
        simp [swapOpt, hca, hcb]
    · rfl

/-- **Kempe Component Swap Preservation Lemma**:
    Swapping `α ↔ β` on `comp(v)` preserves properness on `E`, preserves all missing colors
    outside `{α, β}` everywhere, preserves all colors incident to vertices outside `comp(v)`,
    and turns a missing `β` at `v` into a missing `α` at `v` (when `α ≠ β`). -/
theorem swapKempe_proper {k : ℕ} {E : Finset (Sym2 V)} (hnd : ∀ e ∈ E, ¬ e.IsDiag)
    {col : Sym2 V → Option (Fin k)} (hcol : IsProper k E col)
    {α β : Fin k} (hαβ : α ≠ β) (v : V) :
    IsProper k E (swapKempe col α β v) ∧
    (∀ u c, c ≠ α → c ≠ β → Missing col u c → Missing (swapKempe col α β v) u c) ∧
    (Missing col v β → Missing (swapKempe col α β v) v α) := by
  classical
  have hdom : ∀ e : Sym2 V, (swapKempe col α β v e).isSome ↔ e ∈ E := by
    intro e
    unfold swapKempe
    split_ifs
    · rw [swapOpt_isSome, hcol.hdom]
    · exact hcol.hdom e
  have hprop : ∀ x y₁ y₂ : V, ∀ c : Fin k,
      swapKempe col α β v s(x, y₁) = some c →
      swapKempe col α β v s(x, y₂) = some c → y₁ = y₂ := by
    intro x y₁ y₂ c h1 h2
    -- Helper: relate swapKempe s(x, y) = some c to original col s(x, y) and reachability of x
    have hval : ∀ y : V, swapKempe col α β v s(x, y) = some c →
        (c = α ∧ ((KempeReach col α β v x ∧ col s(x, y) = some β) ∨
                  (¬ KempeReach col α β v x ∧ col s(x, y) = some α))) ∨
        (c = β ∧ ((KempeReach col α β v x ∧ col s(x, y) = some α) ∨
                  (¬ KempeReach col α β v x ∧ col s(x, y) = some β))) ∨
        (c ≠ α ∧ c ≠ β ∧ col s(x, y) = some c) := by
      intro y hy
      unfold swapKempe at hy
      by_cases hnone : col s(x, y) = none
      · rw [hnone] at hy
        split_ifs at hy <;> simp [swapOpt] at hy
      · obtain ⟨d, hc⟩ := Option.ne_none_iff_exists'.mp hnone
        rw [hc] at hy
        by_cases hd : d = α ∨ d = β
        · have hcab : col s(x, y) = some α ∨ col s(x, y) = some β := by
            rcases hd with hdα | hdβ
            · exact Or.inl (hdα ▸ hc)
            · exact Or.inr (hdβ ▸ hc)
          have heq_reach := (kempeReach_edge_iff (v := v) hnd hcol hcab).2
          by_cases hrx : KempeReach col α β v x
          · have hex : ∃ u, u ∈ s(x, y) ∧ KempeReach col α β v u := heq_reach.mpr hrx
            simp only [hex, ↓reduceIte, swapOpt] at hy
            rcases hd with hdα | hdβ
            · subst d
              simp only [↓reduceIte, Option.some.injEq] at hy
              exact Or.inr (Or.inl ⟨hy.symm, Or.inl ⟨hrx, hc⟩⟩)
            · subst d
              have hβα : β ≠ α := hαβ.symm
              simp only [hβα, ↓reduceIte, Option.some.injEq] at hy
              exact Or.inl ⟨hy.symm, Or.inl ⟨hrx, hc⟩⟩
          · have hnex : ¬ ∃ u, u ∈ s(x, y) ∧ KempeReach col α β v u := fun h => hrx (heq_reach.mp h)
            simp only [hnex, ↓reduceIte, Option.some.injEq] at hy
            rcases hd with hdα | hdβ
            · rw [hdα] at hy hc
              exact Or.inl ⟨hy.symm, Or.inr ⟨hrx, hc⟩⟩
            · rw [hdβ] at hy hc
              exact Or.inr (Or.inl ⟨hy.symm, Or.inr ⟨hrx, hc⟩⟩)
        · push Not at hd
          have hdc : d = c := by
            split_ifs at hy
            · simp [swapOpt, hd.1, hd.2] at hy; exact hy
            · exact Option.some.inj hy
          exact Or.inr (Or.inr ⟨hdc ▸ hd.1, hdc ▸ hd.2, hdc ▸ hc⟩)
    rcases hval y₁ h1 with ⟨hcα, ⟨hrx, ho1⟩ | ⟨hnrx, ho1⟩⟩ | ⟨hcβ, ⟨hrx, ho1⟩ | ⟨hnrx, ho1⟩⟩ | ⟨hca, hcb, ho1⟩
    · rcases hval y₂ h2 with ⟨_, ⟨_, ho2⟩ | ⟨hnrx, _⟩⟩ | ⟨hcβ, _⟩ | ⟨hca, _⟩
      · exact hcol.hprop x y₁ y₂ β ho1 ho2
      · exact (hnrx hrx).elim
      · exact (hαβ (hcα.symm.trans hcβ)).elim
      · exact (hca hcα).elim
    · rcases hval y₂ h2 with ⟨_, ⟨hrx, _⟩ | ⟨_, ho2⟩⟩ | ⟨hcβ, _⟩ | ⟨hca, _⟩
      · exact (hnrx hrx).elim
      · exact hcol.hprop x y₁ y₂ α ho1 ho2
      · exact (hαβ (hcα.symm.trans hcβ)).elim
      · exact (hca hcα).elim
    · rcases hval y₂ h2 with ⟨hcα, _⟩ | ⟨_, ⟨_, ho2⟩ | ⟨hnrx, _⟩⟩ | ⟨_, hcb, _⟩
      · exact (hαβ (hcα.symm.trans hcβ)).elim
      · exact hcol.hprop x y₁ y₂ α ho1 ho2
      · exact (hnrx hrx).elim
      · exact (hcb hcβ).elim
    · rcases hval y₂ h2 with ⟨hcα, _⟩ | ⟨_, ⟨hrx, _⟩ | ⟨_, ho2⟩⟩ | ⟨_, hcb, _⟩
      · exact (hαβ (hcα.symm.trans hcβ)).elim
      · exact (hnrx hrx).elim
      · exact hcol.hprop x y₁ y₂ β ho1 ho2
      · exact (hcb hcβ).elim
    · rcases hval y₂ h2 with ⟨hcα, _⟩ | ⟨hcβ, _⟩ | ⟨_, _, ho2⟩
      · exact (hca hcα).elim
      · exact (hcb hcβ).elim
      · exact hcol.hprop x y₁ y₂ c ho1 ho2
  refine ⟨⟨hdom, hprop⟩, ?_, ?_⟩
  · intro u c hca hcb hmiss w hw
    unfold swapKempe at hw
    cases hc : col s(u, w) with
    | none =>
      rw [hc] at hw
      split_ifs at hw <;> simp [swapOpt] at hw
    | some d =>
      rw [hc] at hw
      split_ifs at hw
      · dsimp only [swapOpt] at hw
        by_cases hda : d = α
        · subst hda; simp only [↓reduceIte, Option.some.injEq] at hw; exact hcb hw.symm
        · by_cases hdb : d = β
          · subst hdb; simp only [hda, ↓reduceIte, Option.some.injEq] at hw; exact hca hw.symm
          · simp only [hda, hdb, ↓reduceIte, Option.some.injEq] at hw
            exact hmiss w (hw ▸ hc)
      · exact hmiss w (Option.some.inj hw ▸ hc)
  · intro hmiss w hw
    unfold swapKempe at hw
    have hv_reach : ∃ u, u ∈ s(v, w) ∧ KempeReach col α β v u :=
      ⟨v, Sym2.mem_mk_left v w, Relation.ReflTransGen.refl⟩
    simp only [hv_reach, ↓reduceIte] at hw
    cases hc : col s(v, w) with
    | none => rw [hc] at hw; simp [swapOpt] at hw
    | some d =>
      rw [hc] at hw
      dsimp only [swapOpt] at hw
      by_cases hda : d = α
      · subst hda; simp only [↓reduceIte, Option.some.injEq] at hw; exact hαβ hw.symm
      · by_cases hdb : d = β
        · exact hmiss w (hdb ▸ hc)
        · simp only [hda, hdb, ↓reduceIte, Option.some.injEq] at hw

/-! ### Part 3: Vizing Fans & Structural Fan-Shifting Induction -/

/-- A Vizing fan around center `x` starting at `y₀` in partial coloring `col`:
    `L` is a nodup list with head `y₀`, and for every consecutive pair `(L[i], L[i+1])`,
    `s(x, L[i+1])` is colored with some color `c` that is missing at `L[i]`. -/
structure IsVizingFan {k : ℕ} (col : Sym2 V → Option (Fin k)) (x y₀ : V) (L : List V) : Prop where
  hnodup : L.Nodup
  hhead : L.head? = some y₀
  hstep : ∀ i (hi : i + 1 < L.length),
    ∃ c : Fin k, col s(x, L[i + 1]) = some c ∧ Missing col L[i] c

omit [Fintype V] [DecidableEq V] in
private lemma isVizingFan_singleton {k : ℕ} (col : Sym2 V → Option (Fin k)) (x y₀ : V) :
    IsVizingFan col x y₀ [y₀] where
  hnodup := List.nodup_singleton y₀
  hhead := rfl
  hstep := fun i hi => by simp at hi

omit [Fintype V] in
private lemma isVizingFan_take {k : ℕ} {col : Sym2 V → Option (Fin k)} {x y₀ : V} {L : List V}
    (hfan : IsVizingFan col x y₀ L) {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ L.length) :
    IsVizingFan col x y₀ (L.take m) where
  hnodup := hfan.hnodup.sublist (List.take_sublist m L)
  hhead := by
    cases L with
    | nil => simp at hm; omega
    | cons a t =>
      cases m with
      | zero => omega
      | succ m' => simpa using hfan.hhead
  hstep := fun i hi => by
    have hlen : (L.take m).length = m := List.length_take_of_le hm
    have him : i + 1 < m := by omega
    have hiL : i + 1 < L.length := by omega
    obtain ⟨c, hc1, hc2⟩ := hfan.hstep i hiL
    refine ⟨c, ?_, ?_⟩
    · simpa [List.getElem_take] using hc1
    · simpa [List.getElem_take] using hc2

omit [Fintype V] [DecidableEq V] in
private lemma isVizingFan_append {k : ℕ} {col : Sym2 V → Option (Fin k)} {x y₀ : V} {L : List V}
    (hfan : IsVizingFan col x y₀ L) {w : V} (hw_not : w ∉ L) {c : Fin k}
    (hc_edge : col s(x, w) = some c)
    (hc_miss : ∀ u, L.getLast? = some u → Missing col u c) :
    IsVizingFan col x y₀ (L ++ [w]) where
  hnodup := by
    rw [List.nodup_append]
    refine ⟨hfan.hnodup, List.nodup_singleton w, fun a ha b hb heq => ?_⟩
    rw [List.mem_singleton.mp hb] at heq
    exact hw_not (heq ▸ ha)
  hhead := by
    cases L with
    | nil => exact absurd hfan.hhead (by simp)
    | cons a t => simpa using hfan.hhead
  hstep := fun i hi => by
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < L.length
    · obtain ⟨c', h1, h2⟩ := hfan.hstep i hlt
      refine ⟨c', ?_, ?_⟩
      · rwa [List.getElem_append_left hlt]
      · rwa [List.getElem_append_left (by omega)]
    · have hi_eq : i + 1 = L.length := by omega
      have hL_pos : 0 < L.length := by omega
      have hne : L ≠ [] := List.ne_nil_of_length_pos hL_pos
      have hlast : L.getLast? = some L[i] := by
        rw [List.getLast?_eq_getElem?]
        have : L.length - 1 = i := by omega
        rw [this, List.getElem?_eq_getElem (by omega)]
      refine ⟨c, ?_, ?_⟩
      · have : (L ++ [w])[i + 1] = w := by
          rw [List.getElem_append_right (by omega)]
          simp [hi_eq]
        rwa [this]
      · rw [List.getElem_append_left (by omega)]
        exact hc_miss L[i] hlast

omit [Fintype V] in
/-- **Recursive Fan-Shifting Lemma** (`extend_from_fan`):
    Given a proper partial coloring `col` of `F'` with uncolored edge `s(x, y₀) ∉ F'` (`x ≠ y₀`)
    and a Vizing fan `L` starting at `y₀` whose last vertex `y_k` shares a missing color `β`
    with `x`, there exists a proper coloring of `insert s(x, y₀) F'`. -/
theorem extend_from_fan {k : ℕ} {F' : Finset (Sym2 V)} (hnd : ∀ e ∈ F', ¬ e.IsDiag)
    {col : Sym2 V → Option (Fin k)} (hcol : IsProper k F' col)
    {x y₀ : V} (hxy₀ : x ≠ y₀) (hnot : s(x, y₀) ∉ F')
    {L : List V} (hfan : IsVizingFan col x y₀ L)
    {yLast : V} (hlast : L.getLast? = some yLast)
    {β : Fin k} (hxβ : Missing col x β) (hyβ : Missing col yLast β) :
    ∃ col' : Sym2 V → Option (Fin k), IsProper k (insert s(x, y₀) F') col' := by
  induction L generalizing F' col y₀ with
  | nil => exact absurd hfan.hhead (by simp)
  | cons a rest ih =>
    have ha : a = y₀ := Option.some.inj hfan.hhead
    subst a
    cases rest with
    | nil =>
      -- Base case: L = [y₀], so yLast = y₀, β is missing at both x and y₀ -> color s(x, y₀) := some β!
      have hyL : y₀ = yLast := Option.some.inj hlast
      subst yLast
      let col' : Sym2 V → Option (Fin k) := fun e => if e = s(x, y₀) then some β else col e
      refine ⟨col', ⟨?_, ?_⟩⟩
      · intro e
        dsimp only [col']
        by_cases he : e = s(x, y₀)
        · subst he; simp
        · simp [he, hcol.hdom]
      · intro u w₁ w₂ c h1 h2
        dsimp only [col'] at h1 h2
        by_cases he1 : s(u, w₁) = s(x, y₀) <;> by_cases he2 : s(u, w₂) = s(x, y₀)
        · rw [← he2] at he1
          rcases Sym2.eq_iff.mp he1 with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exfalso
            rcases Sym2.eq_iff.mp he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxy₀ rfl
            · exact hxy₀ rfl
        · simp only [he1, he2, ↓reduceIte, Option.some.injEq] at h1 h2
          subst h1
          rcases Sym2.eq_iff.mp he1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact (hxβ w₂ h2).elim
          · exact (hyβ w₂ h2).elim
        · simp only [he1, he2, ↓reduceIte, Option.some.injEq] at h1 h2
          subst h2
          rcases Sym2.eq_iff.mp he2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact (hxβ w₁ h1).elim
          · exact (hyβ w₁ h1).elim
        · simp only [he1, he2, ↓reduceIte] at h1 h2
          exact hcol.hprop u w₁ w₂ c h1 h2
    | cons y₁ tail =>
      -- Inductive step: rotate the uncolored edge from s(x, y₀) to s(x, y₁) using c₀ = col s(x, y₁)!
      obtain ⟨c₀, hc0_edge, hc0_miss⟩ := hfan.hstep 0 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hc0_edge hc0_miss
      have hxy1_mem : s(x, y₁) ∈ F' := (hcol.hdom s(x, y₁)).mp (by simp [hc0_edge])
      have hxy1_ne : x ≠ y₁ := ne_of_col_some hnd hcol hc0_edge
      have hy0_ne_y1 : y₀ ≠ y₁ := fun heq => (List.nodup_cons.mp hfan.hnodup).1 (heq ▸ List.mem_cons_self)
      have he_ne : s(x, y₀) ≠ s(x, y₁) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, _⟩
        · exact hy0_ne_y1 h
        · exact hxy1_ne h1
      let F'' : Finset (Sym2 V) := (insert s(x, y₀) F').erase s(x, y₁)
      have hF''_eq : insert s(x, y₁) F'' = insert s(x, y₀) F' := by
        dsimp only [F'']
        exact Finset.insert_erase (Finset.mem_insert_of_mem hxy1_mem)
      have hnd'' : ∀ e ∈ F'', ¬ e.IsDiag := by
        intro e he
        rcases Finset.mem_insert.mp (Finset.mem_erase.mp he).2 with rfl | heF'
        · rwa [Sym2.mk_isDiag_iff]
        · exact hnd e heF'
      let col₁ : Sym2 V → Option (Fin k) := fun e =>
        if e = s(x, y₁) then none
        else if e = s(x, y₀) then some c₀
        else col e
      have hcol₁ : IsProper k F'' col₁ := by
        refine ⟨?_, ?_⟩
        · intro e
          dsimp only [col₁, F'']
          by_cases h1 : e = s(x, y₁)
          · subst h1; simp
          · by_cases h0 : e = s(x, y₀)
            · subst h0; simp [h1]
            · simp [h1, h0, hcol.hdom]
        · intro u w₁ w₂ c h1 h2
          dsimp only [col₁] at h1 h2
          by_cases ha1 : s(u, w₁) = s(x, y₁)
          · simp [ha1] at h1
          · by_cases ha2 : s(u, w₂) = s(x, y₁)
            · simp [ha2] at h2
            · simp only [ha1, ha2, ↓reduceIte] at h1 h2
              by_cases hb1 : s(u, w₁) = s(x, y₀) <;> by_cases hb2 : s(u, w₂) = s(x, y₀)
              · rw [← hb2] at hb1
                rcases Sym2.eq_iff.mp hb1 with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
                · rfl
                · exfalso
                  rcases Sym2.eq_iff.mp hb2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hxy₀ rfl
                  · exact hxy₀ rfl
              · simp only [hb1, hb2, ↓reduceIte, Option.some.injEq] at h1 h2
                subst h1
                rcases Sym2.eq_iff.mp hb1 with ⟨hux, _⟩ | ⟨huy, _⟩
                · subst u
                  have hw2_eq : w₂ = y₁ := hcol.hprop x w₂ y₁ c₀ h2 hc0_edge
                  exact (ha2 (hw2_eq ▸ rfl)).elim
                · subst u
                  exact (hc0_miss w₂ h2).elim
              · simp only [hb1, hb2, ↓reduceIte, Option.some.injEq] at h1 h2
                subst h2
                rcases Sym2.eq_iff.mp hb2 with ⟨hux, _⟩ | ⟨huy, _⟩
                · subst u
                  have hw1_eq : w₁ = y₁ := hcol.hprop x w₁ y₁ c₀ h1 hc0_edge
                  exact (ha1 (hw1_eq ▸ rfl)).elim
                · subst u
                  exact (hc0_miss w₁ h1).elim
              · simp only [hb1, hb2, ↓reduceIte] at h1 h2
                exact hcol.hprop u w₁ w₂ c h1 h2
      have hmiss_pres : ∀ u c, u ≠ x → u ≠ y₀ → Missing col u c → Missing col₁ u c := by
        intro u c hux huy0 hm w hw
        dsimp only [col₁] at hw
        by_cases h1 : s(u, w) = s(x, y₁)
        · simp [h1] at hw
        · have h0 : s(u, w) ≠ s(x, y₀) := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hux rfl
            · exact huy0 rfl
          simp only [h1, h0, ↓reduceIte] at hw
          exact hm w hw
      have hx_not_in_tail : ∀ u ∈ y₁ :: tail, u ≠ x ∧ u ≠ y₀ := by
        intro u hu
        have huy0 : u ≠ y₀ := fun heq => (List.nodup_cons.mp hfan.hnodup).1 (heq ▸ hu)
        have hux : u ≠ x := by
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu
          obtain ⟨c, hc, _⟩ := hfan.hstep idx (by simp at hidx ⊢; omega)
          exact (ne_of_col_some hnd hcol hc).symm
        exact ⟨hux, huy0⟩
      have hfan₁ : IsVizingFan col₁ x y₁ (y₁ :: tail) := by
        refine ⟨(List.nodup_cons.mp hfan.hnodup).2, rfl, fun i hi => ?_⟩
        obtain ⟨c, hc_edge, hc_miss⟩ := hfan.hstep (i + 1) (by simp at hi ⊢; omega)
        simp only [List.getElem_cons_succ] at hc_edge hc_miss
        have hu_mem : (y₁ :: tail)[i] ∈ y₁ :: tail := List.getElem_mem _
        have hv_mem : (y₁ :: tail)[i + 1] ∈ y₁ :: tail := List.getElem_mem _
        have hv_ne_y1 : (y₁ :: tail)[i + 1] ≠ y₁ := by
          have hnd_tl := (List.nodup_cons.mp hfan.hnodup).2
          intro heq
          have heq' : (y₁ :: tail)[(⟨i + 1, hi⟩ : Fin (y₁ :: tail).length).val] =
              (y₁ :: tail)[(⟨0, Nat.succ_pos _⟩ : Fin (y₁ :: tail).length).val] := heq
          have hfin := List.nodup_iff_injective_getElem.mp hnd_tl heq'
          simp at hfin
        have hv_ne_y0 : (y₁ :: tail)[i + 1] ≠ y₀ := (hx_not_in_tail _ hv_mem).2
        have hne1 : s(x, (y₁ :: tail)[i + 1]) ≠ s(x, y₁) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, _⟩
          · exact hv_ne_y1 h
          · exact hxy1_ne h1
        have hne0 : s(x, (y₁ :: tail)[i + 1]) ≠ s(x, y₀) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, _⟩
          · exact hv_ne_y0 h
          · exact hxy₀ h1
        refine ⟨c, ?_, hmiss_pres _ _ (hx_not_in_tail _ hu_mem).1 (hx_not_in_tail _ hu_mem).2 hc_miss⟩
        dsimp only [col₁]
        simp only [hne1, hne0, ↓reduceIte]
        exact hc_edge
      have hxβ₁ : Missing col₁ x β := by
        intro w hw
        dsimp only [col₁] at hw
        by_cases h1 : s(x, w) = s(x, y₁)
        · simp [h1] at hw
        · by_cases h0 : s(x, w) = s(x, y₀)
          · simp only [h1, ↓reduceIte] at hw
            simp only [h0, ↓reduceIte] at hw
            exact hxβ y₁ (Option.some.inj hw ▸ hc0_edge)
          · simp only [h1, h0, ↓reduceIte] at hw
            exact hxβ w hw
      have hlast₁ : (y₁ :: tail).getLast? = some yLast := by simpa using hlast
      have hyLast_mem : yLast ∈ y₁ :: tail := List.mem_of_getLast? hlast₁
      have hyβ₁ : Missing col₁ yLast β :=
        hmiss_pres _ _ (hx_not_in_tail _ hyLast_mem).1 (hx_not_in_tail _ hyLast_mem).2 hyβ
      have hnot₁ : s(x, y₁) ∉ F'' := Finset.notMem_erase s(x, y₁) _
      obtain ⟨col', hcol'⟩ := ih hnd'' hcol₁ hxy1_ne hnot₁ hfan₁ hlast₁ hxβ₁ hyβ₁
      exact ⟨col', hF''_eq ▸ hcol'⟩

/-- Every uncolored edge `s(x, y₀)` admits a maximal Vizing fan (cannot be extended by any `w ∉ L`). -/
private lemma exists_maximal_vizing_fan {k : ℕ} {col : Sym2 V → Option (Fin k)} (x y₀ : V) :
    ∃ L : List V, IsVizingFan col x y₀ L ∧
      ∀ (w : V) (c : Fin k), w ∉ L → col s(x, w) = some c →
        ∀ u, L.getLast? = some u → ¬ Missing col u c := by
  suffices h : ∀ fuel : ℕ, ∀ L : List V,
      IsVizingFan col x y₀ L → Fintype.card V - L.length ≤ fuel →
      ∃ L' : List V, IsVizingFan col x y₀ L' ∧
        ∀ (w : V) (c : Fin k), w ∉ L' → col s(x, w) = some c →
          ∀ u, L'.getLast? = some u → ¬ Missing col u c by
    exact h (Fintype.card V) [y₀] (isVizingFan_singleton col x y₀) (Nat.sub_le _ _)
  intro fuel
  induction fuel with
  | zero =>
    intro L hfan hlen
    refine ⟨L, hfan, fun w c hw_not _ _ _ _ => ?_⟩
    have hcard : L.length ≤ Fintype.card V := hfan.hnodup.length_le_card
    have heq : L.length = Fintype.card V := by omega
    have hlt : (w :: L).length ≤ Fintype.card V :=
      (List.nodup_cons.mpr ⟨hw_not, hfan.hnodup⟩).length_le_card
    simp at hlt
    omega
  | succ fuel ih =>
    intro L hfan hlen
    by_cases hext : ∃ w c, w ∉ L ∧ col s(x, w) = some c ∧ ∀ u, L.getLast? = some u → Missing col u c
    · obtain ⟨w, c, hw_not, hcw, hmiss⟩ := hext
      have hfan' := isVizingFan_append hfan hw_not hcw hmiss
      have hle_card : (L ++ [w]).length ≤ Fintype.card V := hfan'.hnodup.length_le_card
      rw [List.length_append, List.length_singleton] at hle_card
      exact ih (L ++ [w]) hfan' (by rw [List.length_append, List.length_singleton]; omega)
    · push Not at hext
      refine ⟨L, hfan, fun w c hw_not hcw u hlast hmiss => ?_⟩
      obtain ⟨u', hlast', hnot_miss⟩ := hext w c hw_not hcw
      have hu : u' = u := Option.some.inj (hlast'.symm.trans hlast)
      exact hnot_miss (hu ▸ hmiss)

/-! ### Part 4: Vizing's Edge-Coloring Theorem (1964) & Matching Lower Bound -/

/-- **Vizing's Edge-Coloring Theorem (1964)** (proved 100% from scratch):
    Every finite simple graph `E : Finset (Sym2 V)` (no loops) with maximum vertex degree at most `Δ`
    admits a proper edge coloring with `Δ + 1` colors (`Fin (Δ + 1)`). -/
theorem vizing_edge_coloring_theorem {Δ : ℕ} (E : Finset (Sym2 V))
    (hnd : ∀ e ∈ E, ¬ e.IsDiag) (hdeg : ∀ v : V, deg E v ≤ Δ) :
    ∃ col : Sym2 V → Option (Fin (Δ + 1)), IsProper (Δ + 1) E col := by
  induction E using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => none, ⟨fun e => by simp, fun _ _ _ _ h => by cases h⟩⟩
  | @insert e F' he ih =>
    have hnd' : ∀ e' ∈ F', ¬ e'.IsDiag := fun e' he' => hnd e' (Finset.mem_insert_of_mem he')
    have hdeg' : ∀ v : V, deg F' v ≤ Δ := fun v =>
      le_trans (Finset.card_le_card fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact Finset.mem_insert_of_mem hw) (hdeg v)
    obtain ⟨col, hcol⟩ := ih hnd' hdeg'
    -- Unpack e = s(x, y₀) with x ≠ y₀
    induction e using Sym2.ind with
    | _ x y₀ =>
      have hxy₀ : x ≠ y₀ := by
        have h := hnd s(x, y₀) (Finset.mem_insert_self _ _)
        rwa [Sym2.mk_isDiag_iff] at h
      obtain ⟨L, hfan, hmax⟩ := exists_maximal_vizing_fan (col := col) x y₀
      have hL_ne : L ≠ [] := by intro h0; simp [h0] at hfan; exact absurd hfan.hhead (by simp)
      have hL_pos : 0 < L.length := List.length_pos_of_ne_nil hL_ne
      let yLast := L[L.length - 1]
      have hlast : L.getLast? = some yLast := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      obtain ⟨β, hβ_last⟩ := exists_missing hcol (hdeg' yLast)
      -- Case 1: β is also missing at x -> directly shift the fan!
      by_cases hxβ : Missing col x β
      · exact extend_from_fan hnd' hcol hxy₀ he hfan hlast hxβ hβ_last
      -- Case 2: β is present at x on some edge s(x, w)
      · unfold Missing at hxβ
        push Not at hxβ
        obtain ⟨w, hxw⟩ := hxβ
        -- By maximality of L, w ∈ L!
        have hw_mem : w ∈ L := by
          by_contra hw_not
          exact hmax w β hw_not hxw yLast hlast hβ_last
        obtain ⟨j, hj_lt, hw_eq⟩ := List.getElem_of_mem hw_mem
        have hxj : col s(x, L[j]) = some β := hw_eq ▸ hxw
        -- Show 1 ≤ j (since s(x, y₀) ∉ F') and j < L.length - 1 (since β is missing at yLast)
        have hj_pos : 1 ≤ j := by
          by_contra hj0
          have hj_eq : j = 0 := by omega
          have hL0 : L[0] = y₀ := by
            cases L with
            | nil => exact (hL_ne rfl).elim
            | cons a t => exact Option.some.inj hfan.hhead
          have hmem : s(x, y₀) ∈ F' := (hcol.hdom s(x, y₀)).mp (by
            have : col s(x, L[0]) = some β := by simpa [hj_eq] using hxj
            rw [hL0] at this; simp [this])
          exact he hmem
        have hj_lt_last : j < L.length - 1 := by
          by_contra hge
          have hj_eq : j = L.length - 1 := by omega
          have : col s(yLast, x) = some β := by
            rw [Sym2.eq_swap]; dsimp only [yLast]; simpa [hj_eq] using hxj
          exact hβ_last x this
        -- Note β is ALSO missing at L[j - 1] (by the fan property at index j - 1)!
        have hβ_jm1 : Missing col L[j - 1] β := by
          obtain ⟨c, hc_edge, hc_miss⟩ := hfan.hstep (j - 1) (by omega)
          have hidx : j - 1 + 1 = j := by omega
          have hce : col s(x, L[j]) = some c := by simpa [hidx] using hc_edge
          have hcb : c = β := Option.some.inj (hce.symm.trans hxj)
          exact hcb ▸ hc_miss
        -- Pick α missing at x (so α ≠ β)
        obtain ⟨α, hxα⟩ := exists_missing hcol (hdeg' x)
        have hαβ : α ≠ β := fun h => hxα L[j] (h ▸ hxj)
        -- Key observation: for every i with i + 1 < L.length and i ≠ j - 1, the step color c_i ∉ {α, β}!
        have hstep_ne : ∀ i (hi : i + 1 < L.length) (c : Fin (Δ + 1)),
            col s(x, L[i + 1]) = some c → c ≠ α ∧ (i ≠ j - 1 → c ≠ β) := by
          intro i hi c hc
          refine ⟨fun h => hxα L[i + 1] (h ▸ hc), fun hne h => ?_⟩
          have heq_v : L[i + 1] = L[j] := hcol.hprop x L[i + 1] L[j] β (h ▸ hc) hxj
          have heq_idx : (⟨i + 1, hi⟩ : Fin L.length) = ⟨j, hj_lt⟩ :=
            List.nodup_iff_injective_getElem.mp hfan.hnodup heq_v
          have : i + 1 = j := congrArg Fin.val heq_idx
          omega
        -- Split on whether L[j - 1] is in the (α, β)-Kempe component of x!
        by_cases hreach_jm1 : KempeReach col α β x L[j - 1]
        · -- Case 2a: L[j - 1] ∈ comp(x). By Three-Endpoints-Impossible, yLast ∉ comp(x) and yLast ∉ comp(L[j - 1])!
          have hx_ne_jm1 : x ≠ L[j - 1] := by
            intro h
            have hcol_j : col s(x, L[j]) = some β := hxj
            rw [h] at hcol_j
            exact hβ_jm1 L[j] hcol_j
          have hx_ne_last : x ≠ yLast := by
            intro h
            have hcol_j : col s(x, L[j]) = some β := hxj
            rw [h] at hcol_j
            exact hβ_last L[j] hcol_j
          have hjm1_ne_last : L[j - 1] ≠ yLast := by
            intro h
            have heq_idx : (⟨j - 1, by omega⟩ : Fin L.length) = ⟨L.length - 1, by omega⟩ :=
              List.nodup_iff_injective_getElem.mp hfan.hnodup h
            have : j - 1 = L.length - 1 := congrArg Fin.val heq_idx
            omega
          have hnot_reach_last : ¬ KempeReach col α β x yLast := fun hrl =>
            not_three_deg_le_one
              (fun {_ _} => kempeAdj_symm)
              (fun _ _ _ _ => kempeAdj_deg_le_two hcol)
              hx_ne_jm1 hx_ne_last hjm1_ne_last
              (fun _ _ => kempeAdj_deg_le_one_of_missing hcol (Or.inl hxα))
              (fun _ _ => kempeAdj_deg_le_one_of_missing hcol (Or.inr hβ_jm1))
              (fun _ _ => kempeAdj_deg_le_one_of_missing hcol (Or.inr hβ_last))
              hreach_jm1 hrl
          have hnot_reach_x : ¬ KempeReach col α β yLast x :=
            fun h => hnot_reach_last (kempeReach_symm h)
          have hnot_reach_jm1' : ¬ KempeReach col α β yLast L[j - 1] :=
            fun h => hnot_reach_last (Relation.ReflTransGen.trans hreach_jm1 (kempeReach_symm h))
          -- Swap α ↔ β on comp(yLast)!
          let col' := swapKempe col α β yLast
          obtain ⟨hcol', hmiss_other, hlast_α⟩ := swapKempe_proper hnd' hcol hαβ yLast
          have hx_unchanged : ∀ w, col' s(x, w) = col s(x, w) :=
            swapKempe_at_vertex_not_reach hnd' hcol hnot_reach_x
          have hjm1_unchanged : ∀ w, col' s(L[j - 1], w) = col s(L[j - 1], w) :=
            swapKempe_at_vertex_not_reach hnd' hcol hnot_reach_jm1'
          have hxα' : Missing col' x α := fun w hw => hxα w (hx_unchanged w ▸ hw)
          have hfan' : IsVizingFan col' x y₀ L := by
            refine ⟨hfan.hnodup, hfan.hhead, fun i hi => ?_⟩
            obtain ⟨c, hc_edge, hc_miss⟩ := hfan.hstep i hi
            refine ⟨c, by rwa [hx_unchanged], ?_⟩
            by_cases hij : i = j - 1
            · subst hij
              intro w hw
              exact hc_miss w (hjm1_unchanged w ▸ hw)
            · have ⟨hca, hcb⟩ := hstep_ne i hi c hc_edge
              exact hmiss_other L[i] c hca (hcb hij) hc_miss
          exact extend_from_fan hnd' hcol' hxy₀ he hfan' hlast hxα' (hlast_α hβ_last)
        · -- Case 2b: L[j - 1] ∉ comp(x)! Swap α ↔ β on comp(L[j - 1]) and shift prefix L.take j!
          have hnot_reach_x : ¬ KempeReach col α β L[j - 1] x :=
            fun h => hreach_jm1 (kempeReach_symm h)
          let col' := swapKempe col α β L[j - 1]
          obtain ⟨hcol', hmiss_other, hjm1_α⟩ := swapKempe_proper hnd' hcol hαβ L[j - 1]
          have hx_unchanged : ∀ w, col' s(x, w) = col s(x, w) :=
            swapKempe_at_vertex_not_reach hnd' hcol hnot_reach_x
          have hxα' : Missing col' x α := fun w hw => hxα w (hx_unchanged w ▸ hw)
          have hfan_pre := isVizingFan_take hfan hj_pos (le_of_lt hj_lt)
          have hfan' : IsVizingFan col' x y₀ (L.take j) := by
            refine ⟨hfan_pre.hnodup, hfan_pre.hhead, fun i hi => ?_⟩
            have hlen_j : (L.take j).length = j := List.length_take_of_le (le_of_lt hj_lt)
            have hij_lt : i + 1 < j := by omega
            obtain ⟨c, hc_edge, hc_miss⟩ := hfan.hstep i (by omega)
            have ⟨hca, hcb⟩ := hstep_ne i (by omega) c hc_edge
            refine ⟨c, ?_, ?_⟩
            · simpa [List.getElem_take, hx_unchanged] using hc_edge
            · simpa [List.getElem_take] using hmiss_other L[i] c hca (hcb (by omega)) hc_miss
          have hlast_pre : (L.take j).getLast? = some L[j - 1] := by
            have hlen_j : (L.take j).length = j := List.length_take_of_le (le_of_lt hj_lt)
            rw [List.getLast?_eq_getElem?, hlen_j, List.getElem?_eq_getElem (by omega)]
            simp [List.getElem_take]
          exact extend_from_fan hnd' hcol' hxy₀ he hfan' hlast_pre hxα' (hjm1_α hβ_jm1)

/-- **Matching Degree Lower Bound**:
    Any proper `k`-edge-coloring of `E` requires `deg E v ≤ k` for every vertex `v`,
    hence `Δ(G) ≤ χ'(G) ≤ Δ(G) + 1`. -/
theorem edge_coloring_lower_bound {k : ℕ} {E : Finset (Sym2 V)}
    {col : Sym2 V → Option (Fin k)} (hcol : IsProper k E col) (v : V) :
    deg E v ≤ k := by
  let nbrs := Finset.univ.filter fun w : V => s(v, w) ∈ E
  have hinj : Set.InjOn (fun w : V => col s(v, w)) (nbrs : Set V) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 : (col s(v, w₁)).isSome := (hcol.hdom _).mpr (Finset.mem_filter.mp hw₁).2
    cases hc : col s(v, w₁) with
    | none => simp [hc] at h1
    | some c =>
      have hc2 : col s(v, w₂) = some c := heq.symm.trans hc
      exact hcol.hprop v w₁ w₂ c hc hc2
  have hsub : nbrs.image (fun w => col s(v, w)) ⊆
      (Finset.univ : Finset (Fin k)).image some := by
    intro o ho
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ho
    have h1 : (col s(v, w)).isSome := (hcol.hdom _).mpr (Finset.mem_filter.mp hw).2
    cases hc : col s(v, w) with
    | none => simp [hc] at h1
    | some c => exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩
  calc
    deg E v = nbrs.card := rfl
    _ = (nbrs.image fun w => col s(v, w)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.univ : Finset (Fin k)).image some).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
    _ = k := by simp

end VizingTheorem
