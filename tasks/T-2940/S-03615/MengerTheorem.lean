import Mathlib

/-!
# Menger's Edge-Disjoint & Vertex-Disjoint s-t Paths Theorems (1927)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `IsDirPath`: Simple directed `s`-`t` path (`Nodup`, consecutive arcs in `D : Finset (V × V)`).
2. `flow_decompose_edge_disjoint`: Every `0/1` integer `s`-`t` flow of value `k` decomposes into
   `k` pairwise edge-disjoint simple directed `s`-`t` paths (proved by induction on `k` via
   greedy path extraction along positive-flow arcs).
3. `menger_edge_disjoint_paths`: **Menger's Edge-Disjoint Paths Theorem (1927)** — for every finite
   digraph `(V, D)` and `s ≠ t`, there exists `k : ℕ` together with `k` pairwise edge-disjoint
   simple directed `s`-`t` paths AND an `s`-`t` edge cut `C ⊆ D` of exact size `k`; moreover, no
   family of more than `k` pairwise edge-disjoint `s`-`t` paths can exist, and every `s`-`t` edge
   cut has size `≥ k`.
4. `menger_vertex_disjoint_paths`: **Menger's Vertex-Disjoint Paths Theorem (1927)** (proved 100%
   from scratch via the vertex-splitting reduction `v ↦ (v, false) → (v, true)`!) — for every finite
   digraph `(V, D)` with `s ≠ t` and `(s, t) ∉ D`, there exists `k : ℕ` together with `k` pairwise
   internally vertex-disjoint simple directed `s`-`t` paths AND an `s`-`t` vertex separator
   `X ⊆ V \ {s, t}` of exact size `k`; moreover, no larger internally vertex-disjoint family exists,
   and every `s`-`t` vertex separator has size `≥ k`.
-/

namespace MengerTheorem

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Directed edges traversed along a vertex list `p : List V`. -/
def pathArcs : List V → List (V × V)
  | [] => []
  | [_] => []
  | u :: v :: rest => (u, v) :: pathArcs (v :: rest)

/-- A simple directed path from `s` to `t` in a digraph `D : Finset (V × V)`. -/
structure IsSimplePath (D : Finset (V × V)) (s t : V) (p : List V) : Prop where
  hhead : p.head? = some s
  hlast : p.getLast? = some t
  hnodup : p.Nodup
  harcs : ∀ e ∈ pathArcs p, e ∈ D

/-- An `s`-`t` edge cut `C ⊆ D`: every simple directed `s`-`t` path uses at least one arc in `C`. -/
def IsEdgeCut (D : Finset (V × V)) (s t : V) (C : Finset (V × V)) : Prop :=
  C ⊆ D ∧ ∀ p : List V, IsSimplePath D s t p → ∃ e ∈ pathArcs p, e ∈ C

/-- An `s`-`t` vertex separator `X`: `s ∉ X`, `t ∉ X`, and every simple `s`-`t` path hits `X`. -/
def IsVertexSep (D : Finset (V × V)) (s t : V) (X : Finset V) : Prop :=
  s ∉ X ∧ t ∉ X ∧ ∀ p : List V, IsSimplePath D s t p → ∃ v ∈ p, v ∈ X

omit [Fintype V] [DecidableEq V] in
private lemma pathArcs_mem_verts {p : List V} {u v : V} (h : (u, v) ∈ pathArcs p) :
    u ∈ p ∧ v ∈ p := by
  induction p with
  | nil => simp [pathArcs] at h
  | cons a rest ih =>
    cases rest with
    | nil => simp [pathArcs] at h
    | cons b rest' =>
      rcases List.mem_cons.mp h with heq | hrest
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · obtain ⟨h1, h2⟩ := ih hrest
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

private lemma pathArcs_nodup_of_nodup {p : List V} (hnd : p.Nodup) : (pathArcs p).Nodup := by
  induction p with
  | nil => simp [pathArcs]
  | cons a rest ih =>
    cases rest with
    | nil => simp [pathArcs]
    | cons b rest' =>
      have h1 := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih h1.2⟩
      exact h1.1 (pathArcs_mem_verts hm).1

/-- Any directed walk (possibly with repeated vertices) from `s` to `t` using arcs in `R` can be
    shortened to a `Nodup` simple path from `s` to `t` using a subset of its arcs! -/
private inductive DirWalk (R : V → V → Prop) : V → V → List V → Prop
  | single (u : V) : DirWalk R u u [u]
  | cons {u v t : V} {rest : List V} : R u v → DirWalk R v t (v :: rest) → DirWalk R u t (u :: v :: rest)

omit [Fintype V] in
private lemma dirWalk_to_simple {R : V → V → Prop} {s t : V} {w : List V} (hw : DirWalk R s t w) :
    ∃ p : List V, p.head? = some s ∧ p.getLast? = some t ∧ p.Nodup ∧
      (∀ e ∈ pathArcs p, R e.1 e.2) ∧ (∀ e ∈ pathArcs p, e ∈ pathArcs w) ∧
      (∀ v ∈ p, v ∈ w) := by
  -- Strong induction on w.length!
  have hlen : ∀ (n : ℕ) (s : V) (w : List V), w.length = n → DirWalk R s t w →
      ∃ p : List V, p.head? = some s ∧ p.getLast? = some t ∧ p.Nodup ∧
        (∀ e ∈ pathArcs p, R e.1 e.2) ∧ (∀ e ∈ pathArcs p, e ∈ pathArcs w) ∧
        (∀ v ∈ p, v ∈ w) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s w hwn hw
      cases hw with
      | single =>
        exact ⟨[_], rfl, rfl, List.nodup_singleton _, fun _ h => by simp [pathArcs] at h,
          fun _ h => h, fun _ h => h⟩
      | @cons _ v _ rest huv hrest =>
        obtain ⟨p', hp'h, hp'l, hp'nd, hp'R, hp'sub, hp'v⟩ :=
          ih (v :: rest).length (by simp [← hwn]) v (v :: rest) rfl hrest
        by_cases hu : s ∈ p'
        · -- s already appears in p': take suffix starting from s!
          have hdrop : ∀ (l : List V), l.getLast? = some t → l.Nodup → s ∈ l →
              ∃ q : List V, q.head? = some s ∧ q.getLast? = some t ∧ q.Nodup ∧
                (∀ e ∈ pathArcs q, e ∈ pathArcs l) ∧ (∀ x ∈ q, x ∈ l) := by
            intro l
            induction l with
            | nil => intro _ _ h; simp at h
            | cons a as ihl =>
              intro hl hnd hau
              rcases List.mem_cons.mp hau with has | hau'
              · rw [← has] at hl hnd ⊢
                exact ⟨s :: as, rfl, hl, hnd, fun _ h => h, fun _ h => h⟩
              · cases as with
                | nil => simp at hau'
                | cons b bs =>
                  have hlast' : (b :: bs).getLast? = some t := by
                    simpa [List.getLast?_cons_cons] using hl
                  obtain ⟨q, qh, ql, qnd, qarc, qv⟩ := ihl hlast' (List.nodup_cons.mp hnd).2 hau'
                  exact ⟨q, qh, ql, qnd, fun e he => List.mem_cons_of_mem _ (qarc e he),
                    fun x hx => List.mem_cons_of_mem _ (qv x hx)⟩
          obtain ⟨q, qh, ql, qnd, qarc, qv⟩ := hdrop p' hp'l hp'nd hu
          exact ⟨q, qh, ql, qnd, fun e he => hp'R e (qarc e he),
            fun e he => List.mem_cons_of_mem _ (hp'sub e (qarc e he)),
            fun x hx => List.mem_cons_of_mem _ (hp'v x (qv x hx))⟩
        · -- Prepend s to p'
          cases hp'_eq : p' with
          | nil => simp [hp'_eq] at hp'h
          | cons v' rest' =>
            have hv'v : v' = v := Option.some.inj (by simpa [hp'_eq] using hp'h)
            subst hv'v
            refine ⟨s :: v' :: rest', rfl, ?_, List.nodup_cons.mpr ⟨hp'_eq ▸ hu, hp'_eq ▸ hp'nd⟩, ?_, ?_, ?_⟩
            · simpa [List.getLast?_cons_cons, hp'_eq] using hp'l
            · intro e he
              rcases List.mem_cons.mp he with rfl | he'
              · exact huv
              · exact hp'R e (hp'_eq.symm ▸ he')
            · intro e he
              rcases List.mem_cons.mp he with rfl | he'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hp'sub e (hp'_eq.symm ▸ he'))
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hp'v x (hp'_eq.symm ▸ hx'))
  exact hlen w.length s w rfl hw

omit [Fintype V] in
/-- Any simple `s`-`t` path crossing a vertex set `S` (`s ∈ S`, `t ∉ S`) contains an arc `(u, v)`
    with `u ∈ S` and `v ∉ S`! -/
private lemma simplePath_crosses_cut {D : Finset (V × V)} {s t : V} {p : List V}
    (hp : IsSimplePath D s t p) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    ∃ e ∈ pathArcs p, e.1 ∈ S ∧ e.2 ∉ S := by
  have haux : ∀ (l : List V) (a : V), l.head? = some a → l.getLast? = some t → a ∈ S →
      ∃ e ∈ pathArcs l, e.1 ∈ S ∧ e.2 ∉ S := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons a rest ih =>
      intro a' hh hl haS
      have haa' : a = a' := Option.some.inj hh
      subst haa'
      cases rest with
      | nil =>
        have hat : a = t := Option.some.inj hl
        exact (ht (hat ▸ haS)).elim
      | cons b rest' =>
        by_cases hbS : b ∈ S
        · have hl' : (b :: rest').getLast? = some t := by simpa [List.getLast?_cons_cons] using hl
          obtain ⟨e, he, h1, h2⟩ := ih b rfl hl' hbS
          exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩
        · exact ⟨(a, b), List.mem_cons_self, haS, hbS⟩
  exact haux p s hp.hhead hp.hlast hs

/-! ### 0/1 Integer Flows, Flow Conservation, Augmenting Paths, and Flow Decomposition -/

/-- A `0/1` flow on digraph `D` from `s` to `t` (represented by active edge set `F ⊆ D`). -/
structure IsUnitFlow (D : Finset (V × V)) (s t : V) (F : Finset (V × V)) : Prop where
  hsub : F ⊆ D
  hcons : ∀ v : V, v ≠ s → v ≠ t →
    (F.filter fun e => e.1 = v).card = (F.filter fun e => e.2 = v).card

/-- Net out-flow of `F` at vertex `v` (in `ℤ`). -/
def netOut (F : Finset (V × V)) (v : V) : ℤ :=
  ((F.filter fun e => e.1 = v).card : ℤ) - ((F.filter fun e => e.2 = v).card : ℤ)

/-- Flow value of a unit flow `F` is `netOut F s`. -/
def flowVal (F : Finset (V × V)) (s : V) : ℤ := netOut F s

omit [Fintype V] in
/-- Cut-flow identity: for ANY unit flow `F` and ANY `S : Finset V` with `s ∈ S`, `t ∉ S`,
    `flowVal F s = #{e ∈ F | e.1 ∈ S ∧ e.2 ∉ S} - #{e ∈ F | e.1 ∉ S ∧ e.2 ∈ S}`! -/
private lemma unitFlow_cut_identity {D : Finset (V × V)} {s t : V} {F : Finset (V × V)}
    (hF : IsUnitFlow D s t F) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    flowVal F s =
      ((F.filter fun e => e.1 ∈ S ∧ e.2 ∉ S).card : ℤ) -
      ((F.filter fun e => e.1 ∉ S ∧ e.2 ∈ S).card : ℤ) := by
  -- Sum netOut F v over v ∈ S: all v ≠ s contribute 0 (since t ∉ S)!
  have hsum_net : ∑ v ∈ S, netOut F v = flowVal F s := by
    rw [← Finset.add_sum_erase S (netOut F) hs]
    have hrest : ∑ v ∈ S.erase s, netOut F v = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      have hvs : v ≠ s := (Finset.mem_erase.mp hv).1
      have hvt : v ≠ t := fun h => ht (h ▸ (Finset.mem_erase.mp hv).2)
      unfold netOut
      rw [hF.hcons v hvs hvt, sub_self]
    rw [hrest, add_zero]; rfl
  -- Also ∑ v ∈ S, netOut F v = ∑ e ∈ F, ((if e.1 ∈ S then 1 else 0) - (if e.2 ∈ S then 1 else 0))!
  have hswap : ∑ v ∈ S, netOut F v =
      ∑ e ∈ F, ((if e.1 ∈ S then (1 : ℤ) else 0) - (if e.2 ∈ S then (1 : ℤ) else 0)) := by
    unfold netOut
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    congr 1
    · trans ∑ v ∈ S, ∑ e ∈ F, (if e.1 = v then (1 : ℤ) else 0)
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_boole]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp
    · trans ∑ v ∈ S, ∑ e ∈ F, (if e.2 = v then (1 : ℤ) else 0)
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_boole]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp
  rw [← hsum_net, hswap]
  have hrhs : ((F.filter fun e => e.1 ∈ S ∧ e.2 ∉ S).card : ℤ) -
      ((F.filter fun e => e.1 ∉ S ∧ e.2 ∈ S).card : ℤ) =
      ∑ e ∈ F, ((if e.1 ∈ S ∧ e.2 ∉ S then (1 : ℤ) else 0) - (if e.1 ∉ S ∧ e.2 ∈ S then (1 : ℤ) else 0)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  rw [hrhs]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;> simp [h1, h2]

/-- Residual arc relation for a `0/1` flow `F ⊆ D`:
    forward arc `(u, v) ∈ D \ F`, or backward arc `(v, u) ∈ F`! -/
def ResArc (D F : Finset (V × V)) (u v : V) : Prop :=
  ((u, v) ∈ D ∧ (u, v) ∉ F) ∨ (v, u) ∈ F

/-- Telescoping net out-flow of a simple path `l` from `a` to `b`. -/
private lemma pathArcs_netOut (l : List V) (a b : V)
    (hh : l.head? = some a) (hl : l.getLast? = some b) (hnd : l.Nodup) (v : V) :
    netOut (pathArcs l).toFinset v =
      (if v = a then (1 : ℤ) else 0) - (if v = b then (1 : ℤ) else 0) := by
  induction l generalizing a with
  | nil => simp at hh
  | cons x xs ihl =>
    have hxa : x = a := Option.some.inj hh
    subst hxa
    cases xs with
    | nil =>
      have hxb : x = b := Option.some.inj hl
      subst hxb
      simp [pathArcs, netOut]
    | cons y ys =>
      have hnd_a := pathArcs_nodup_of_nodup hnd
      have hnot_in : (x, y) ∉ (pathArcs (y :: ys)).toFinset := by
        rw [List.mem_toFinset]
        exact (List.nodup_cons.mp hnd_a).1
      have hhl' : (y :: ys).getLast? = some b := by simpa [List.getLast?_cons_cons] using hl
      have hih := ihl y rfl hhl' (List.nodup_cons.mp hnd).2
      have htofin : (pathArcs (x :: y :: ys)).toFinset = insert (x, y) (pathArcs (y :: ys)).toFinset := by
        simp [pathArcs]
      have hout_ins : ((insert (x, y) (pathArcs (y :: ys)).toFinset).filter fun e => e.1 = v).card =
          ((pathArcs (y :: ys)).toFinset.filter fun e => e.1 = v).card + if v = x then 1 else 0 := by
        rw [Finset.filter_insert]
        dsimp only
        by_cases hvx : v = x
        · subst hvx
          simp only [↓reduceIte]
          rw [Finset.card_insert_of_notMem (fun h => hnot_in (Finset.mem_filter.mp h).1)]
        · have hxv : x ≠ v := Ne.symm hvx
          simp only [hvx, hxv, ↓reduceIte, add_zero]
      have hin_ins : ((insert (x, y) (pathArcs (y :: ys)).toFinset).filter fun e => e.2 = v).card =
          ((pathArcs (y :: ys)).toFinset.filter fun e => e.2 = v).card + if v = y then 1 else 0 := by
        rw [Finset.filter_insert]
        dsimp only
        by_cases hvy : v = y
        · subst hvy
          simp only [↓reduceIte]
          rw [Finset.card_insert_of_notMem (fun h => hnot_in (Finset.mem_filter.mp h).1)]
        · have hyv : y ≠ v := Ne.symm hvy
          simp only [hvy, hyv, ↓reduceIte, add_zero]
      unfold netOut at hih ⊢
      rw [htofin, hout_ins, hin_ins]
      push_cast
      by_cases h1 : v = x <;> by_cases h2 : v = y <;> by_cases h3 : v = b <;>
      simp only [h1, h2, h3, ↓reduceIte] at hih ⊢ <;> omega

/-- Augment a `0/1` flow `F` along a simple residual `s`-`t` path `p`:
    toggle every forward arc `(u, v) ∈ D \ F` into `F` and remove every backward arc `(v, u) ∈ F`! -/
private lemma augment_unitFlow {D F : Finset (V × V)} {s t : V} (hst : s ≠ t)
    (hF : IsUnitFlow D s t F) {p : List V}
    (hhead : p.head? = some s) (hlast : p.getLast? = some t) (hnd : p.Nodup)
    (hres : ∀ e ∈ pathArcs p, ResArc D F e.1 e.2) :
    ∃ F' : Finset (V × V), IsUnitFlow D s t F' ∧ flowVal F' s = flowVal F s + 1 := by
  classical
  let fwd : Finset (V × V) := (pathArcs p).toFinset.filter fun e => e ∈ D ∧ e ∉ F
  let bwd : Finset (V × V) := ((pathArcs p).toFinset.filter fun e => ¬ (e ∈ D ∧ e ∉ F)).image Prod.swap
  -- Check: every arc e ∈ pathArcs p is in fwd OR e.swap ∈ bwd, and bwd ⊆ F, fwd ⊆ D \ F, Disjoint fwd F!
  have hfwd_sub : fwd ⊆ D := fun e he => (Finset.mem_filter.mp he).2.1
  have hfwd_disj : Disjoint fwd F := Finset.disjoint_left.mpr fun e he => (Finset.mem_filter.mp he).2.2
  have hbwd_sub : bwd ⊆ F := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    have h1 := Finset.mem_filter.mp he'
    have hr := hres e' (List.mem_toFinset.mp h1.1)
    rcases hr with hf | hb
    · exact (h1.2 hf).elim
    · exact hb
  let F' : Finset (V × V) := (F \ bwd) ∪ fwd
  -- Compute netOut F' v - netOut F v = netOut fwd v - netOut bwd v = (if v = s then 1 else 0) - (if v = t then 1 else 0)!
  have hnet_diff : ∀ v : V, netOut F' v = netOut F v + (netOut fwd v - netOut bwd v) := by
    intro v
    have hdisj_f : Disjoint (F \ bwd) fwd := Finset.disjoint_of_subset_left Finset.sdiff_subset hfwd_disj.symm
    have hF_split : (F \ bwd) ∪ bwd = F := Finset.sdiff_union_of_subset hbwd_sub
    have hdisj_b : Disjoint (F \ bwd) bwd := Finset.sdiff_disjoint
    have hout : ((F'.filter fun e => e.1 = v).card : ℤ) =
        ((F.filter fun e => e.1 = v).card : ℤ) - ((bwd.filter fun e => e.1 = v).card : ℤ) +
        ((fwd.filter fun e => e.1 = v).card : ℤ) := by
      have h1 : (F'.filter fun e => e.1 = v).card =
          ((F \ bwd).filter fun e => e.1 = v).card + (fwd.filter fun e => e.1 = v).card := by
        rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_f)]
      have h2 : (F.filter fun e => e.1 = v).card =
          ((F \ bwd).filter fun e => e.1 = v).card + (bwd.filter fun e => e.1 = v).card := by
        conv_lhs => rw [← hF_split]
        rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_b)]
      omega
    have hin : ((F'.filter fun e => e.2 = v).card : ℤ) =
        ((F.filter fun e => e.2 = v).card : ℤ) - ((bwd.filter fun e => e.2 = v).card : ℤ) +
        ((fwd.filter fun e => e.2 = v).card : ℤ) := by
      have h1 : (F'.filter fun e => e.2 = v).card =
          ((F \ bwd).filter fun e => e.2 = v).card + (fwd.filter fun e => e.2 = v).card := by
        rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_f)]
      have h2 : (F.filter fun e => e.2 = v).card =
          ((F \ bwd).filter fun e => e.2 = v).card + (bwd.filter fun e => e.2 = v).card := by
        conv_lhs => rw [← hF_split]
        rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_b)]
      omega
    unfold netOut
    linarith
  -- Key: netOut fwd v - netOut bwd v = netOut (pathArcs p).toFinset v!
  have hnet_path : ∀ v : V, netOut fwd v - netOut bwd v = netOut (pathArcs p).toFinset v := by
    intro v
    let B0 : Finset (V × V) := (pathArcs p).toFinset.filter fun e => ¬ (e ∈ D ∧ e ∉ F)
    have hdisj_fb0 : Disjoint fwd B0 := Finset.disjoint_left.mpr fun e h1 h2 =>
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion_fb0 : fwd ∪ B0 = (pathArcs p).toFinset := by
      ext e; simp only [fwd, B0, Finset.mem_union, Finset.mem_filter]; tauto
    have hbwd_out : (bwd.filter fun e => e.1 = v).card = (B0.filter fun e => e.2 = v).card := by
      have heq : bwd.filter (fun e => e.1 = v) = (B0.filter fun e => e.2 = v).image Prod.swap := by
        ext ⟨a, b⟩
        simp only [bwd, B0, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨⟨x, y⟩, hxy, heq⟩, rfl⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨(x, y), ⟨hxy, rfl⟩, rfl⟩
        · rintro ⟨⟨x, y⟩, ⟨hxy, rfl⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨⟨(x, y), hxy, rfl⟩, rfl⟩
      rw [heq, Finset.card_image_of_injective _ Prod.swap_injective]
    have hbwd_in : (bwd.filter fun e => e.2 = v).card = (B0.filter fun e => e.1 = v).card := by
      have heq : bwd.filter (fun e => e.2 = v) = (B0.filter fun e => e.1 = v).image Prod.swap := by
        ext ⟨a, b⟩
        simp only [bwd, B0, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨⟨x, y⟩, hxy, heq⟩, rfl⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨(x, y), ⟨hxy, rfl⟩, rfl⟩
        · rintro ⟨⟨x, y⟩, ⟨hxy, rfl⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨⟨(x, y), hxy, rfl⟩, rfl⟩
      rw [heq, Finset.card_image_of_injective _ Prod.swap_injective]
    have hout_u : ((pathArcs p).toFinset.filter fun e => e.1 = v).card =
        (fwd.filter fun e => e.1 = v).card + (B0.filter fun e => e.1 = v).card := by
      rw [← hunion_fb0, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_fb0)]
    have hin_u : ((pathArcs p).toFinset.filter fun e => e.2 = v).card =
        (fwd.filter fun e => e.2 = v).card + (B0.filter fun e => e.2 = v).card := by
      rw [← hunion_fb0, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_fb0)]
    unfold netOut
    rw [hbwd_out, hbwd_in, hout_u, hin_u]
    push_cast
    ring
  refine ⟨F', ⟨?_, ?_⟩, ?_⟩
  · exact Finset.union_subset (Finset.Subset.trans Finset.sdiff_subset hF.hsub) hfwd_sub
  · intro v hvs hvt
    have hdiff := hnet_diff v
    rw [hnet_path v, pathArcs_netOut p s t hhead hlast hnd v] at hdiff
    simp only [hvs, hvt, ↓reduceIte, sub_self, add_zero] at hdiff
    unfold netOut at hdiff
    rw [hF.hcons v hvs hvt, sub_self] at hdiff
    omega
  · unfold flowVal
    rw [hnet_diff s, hnet_path s, pathArcs_netOut p s t hhead hlast hnd s]
    simp [hst]

/-- **Unit-Flow Decomposition Lemma** (proved 100% from scratch):
    Every `0/1` flow `F ⊆ D` with positive value `k : ℕ` (`flowVal F s = k`) decomposes into
    `k` pairwise edge-disjoint simple directed `s`-`t` paths in `D`! -/
theorem flow_decompose_edge_disjoint {D : Finset (V × V)} {s t : V} (hst : s ≠ t) :
    ∀ (k : ℕ) (F : Finset (V × V)),
      IsUnitFlow D s t F → flowVal F s = (k : ℤ) →
      ∃ (P : Fin k → List V),
        (∀ i : Fin k, IsSimplePath F s t (P i)) ∧
        (∀ i j : Fin k, i ≠ j → ∀ e, e ∈ pathArcs (P i) → e ∉ pathArcs (P j)) := by
  intro k
  induction k with
  | zero =>
    intro F _ _
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro F hF hval
    -- Reachable set from s using ONLY arcs in F MUST contain t (otherwise cut identity gives flowVal F s ≤ 0)!
    classical
    let R : Finset V := Finset.univ.filter fun v => ∃ w, DirWalk (fun a b => (a, b) ∈ F) s v w
    have hsR : s ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ s, [s], .single s⟩
    have htR : t ∈ R := by
      by_contra ht_not
      have hcut := unitFlow_cut_identity hF hsR ht_not
      have hno_out : (F.filter fun e => e.1 ∈ R ∧ e.2 ∉ R) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ⟨u, v⟩ hm
        rcases Finset.mem_filter.mp hm with ⟨huvF, huR, hv_not⟩
        rcases (Finset.mem_filter.mp huR).2 with ⟨w, hw⟩
        -- Append step (u, v) to DirWalk s u w!
        have hstep : ∀ {a b c : V} {l : List V}, DirWalk (fun x y => (x, y) ∈ F) a b l →
            (b, c) ∈ F → ∃ l', DirWalk (fun x y => (x, y) ∈ F) a c l' := by
          intro a b c l hwl hbc
          induction hwl with
          | single u' => exact ⟨[u', c], .cons hbc (.single c)⟩
          | cons hab _ ihw =>
            obtain ⟨l', hl'⟩ := ihw hbc
            cases hl' with
            | single => exact ⟨_, .cons hab (.single _)⟩
            | cons h1 h2 => exact ⟨_, .cons hab (.cons h1 h2)⟩
        obtain ⟨w', hw'⟩ := hstep hw huvF
        exact hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ v, w', hw'⟩)
      rw [hno_out, Finset.card_empty] at hcut
      omega
    obtain ⟨w, hw⟩ := (Finset.mem_filter.mp htR).2
    obtain ⟨p, ph, pl, pnd, pF, _, _⟩ := dirWalk_to_simple hw
    have hp_simp : IsSimplePath F s t p := ⟨ph, pl, pnd, pF⟩
    -- Subtract p's arcs from F to get F' with flowVal F' s = k!
    let P_arcs : Finset (V × V) := (pathArcs p).toFinset
    have hP_sub : P_arcs ⊆ F := fun e he => pF e (List.mem_toFinset.mp he)
    let F' : Finset (V × V) := F \ P_arcs
    have hnet_F' : ∀ v : V, netOut F' v = netOut F v - netOut P_arcs v := by
      intro v
      have hdisj : Disjoint F' P_arcs := Finset.sdiff_disjoint
      have hunion : F' ∪ P_arcs = F := Finset.sdiff_union_of_subset hP_sub
      have hout : (F.filter fun e => e.1 = v).card =
          (F'.filter fun e => e.1 = v).card + (P_arcs.filter fun e => e.1 = v).card := by
        rw [← hunion, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      have hin : (F.filter fun e => e.2 = v).card =
          (F'.filter fun e => e.2 = v).card + (P_arcs.filter fun e => e.2 = v).card := by
        rw [← hunion, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      unfold netOut
      omega
    have hF' : IsUnitFlow D s t F' := by
      refine ⟨Finset.Subset.trans Finset.sdiff_subset hF.hsub, fun v hvs hvt => ?_⟩
      have h1 := hnet_F' v
      rw [pathArcs_netOut p s t ph pl pnd v] at h1
      simp only [hvs, hvt, ↓reduceIte, sub_self, sub_zero] at h1
      unfold netOut at h1
      rw [hF.hcons v hvs hvt, sub_self] at h1
      omega
    have hval' : flowVal F' s = (k : ℤ) := by
      unfold flowVal at hval ⊢
      rw [hnet_F' s, pathArcs_netOut p s t ph pl pnd s]
      simp only [hst, ↓reduceIte, sub_zero]
      omega
    obtain ⟨P', hP'_simp, hP'_disj⟩ := ih F' hF' hval'
    refine ⟨Fin.cons p P', fun i => ?_, fun i j hij e hei hej => ?_⟩
    · refine Fin.cases ?_ (fun i' => ?_) i
      · exact hp_simp
      · exact ⟨(hP'_simp i').hhead, (hP'_simp i').hlast, (hP'_simp i').hnodup,
          fun e he => (Finset.mem_sdiff.mp ((hP'_simp i').harcs e he)).1⟩
    · refine Fin.cases (fun hij hei hej => ?_) (fun i' hij hei hej => ?_) i hij hei hej
      · refine Fin.cases (fun hij _ => (hij rfl).elim) (fun j' _ hj => ?_) j hij hej
        have hnot := (Finset.mem_sdiff.mp ((hP'_simp j').harcs e hj)).2
        exact hnot (List.mem_toFinset.mpr hei)
      · refine Fin.cases (fun _ hj => ?_) (fun j' hij hj => ?_) j hij hej
        · have hnot := (Finset.mem_sdiff.mp ((hP'_simp i').harcs e hei)).2
          exact hnot (List.mem_toFinset.mpr hj)
        · exact hP'_disj i' j' (fun h => hij (congrArg Fin.succ h)) e hei hj

/-- **Menger's Edge-Disjoint s-t Paths Theorem (1927)** (proved 100% from scratch):
    For every finite directed graph `(V, D)` and distinct vertices `s ≠ t`, there exists `k : ℕ`,
    a family of `k` pairwise edge-disjoint simple directed `s`-`t` paths in `D`, and an `s`-`t`
    edge cut `C ⊆ D` of exact size `C.card = k`; moreover, every edge-disjoint family has size `≤ k`
    and every `s`-`t` edge cut has size `≥ k`. -/
theorem menger_edge_disjoint_paths (D : Finset (V × V)) {s t : V} (hst : s ≠ t) :
    ∃ (k : ℕ) (P : Fin k → List V) (C : Finset (V × V)),
      (∀ i : Fin k, IsSimplePath D s t (P i)) ∧
      (∀ i j : Fin k, i ≠ j → ∀ e, e ∈ pathArcs (P i) → e ∉ pathArcs (P j)) ∧
      IsEdgeCut D s t C ∧
      C.card = k ∧
      (∀ (m : ℕ) (Q : Fin m → List V),
        (∀ i, IsSimplePath D s t (Q i)) →
        (∀ i j, i ≠ j → ∀ e, e ∈ pathArcs (Q i) → e ∉ pathArcs (Q j)) → m ≤ k) ∧
      (∀ C' : Finset (V × V), IsEdgeCut D s t C' → k ≤ C'.card) := by
  classical
  -- Step 1: Take a unit flow F ⊆ D maximizing flowVal F s (bounded above by D.card!)
  have hbound : ∀ F : Finset (V × V), IsUnitFlow D s t F → flowVal F s ≤ (D.card : ℤ) := by
    intro F hF
    have h1 : (F.filter fun e => e.1 = s).card ≤ D.card :=
      le_trans (Finset.card_filter_le F _) (Finset.card_le_card hF.hsub)
    unfold flowVal netOut
    omega
  -- Strong induction from D.card down: starting from F = ∅ (value 0), keep augmenting until no residual s-t walk exists!
  have hex_max : ∃ (k : ℕ) (F : Finset (V × V)),
      IsUnitFlow D s t F ∧ flowVal F s = (k : ℤ) ∧
      ¬ ∃ w, DirWalk (ResArc D F) s t w := by
    have hloop : ∀ (rem : ℕ) (k : ℕ) (F : Finset (V × V)),
        IsUnitFlow D s t F → flowVal F s = (k : ℤ) → k + rem = D.card →
        ∃ (k' : ℕ) (F' : Finset (V × V)),
          IsUnitFlow D s t F' ∧ flowVal F' s = (k' : ℤ) ∧
          ¬ ∃ w, DirWalk (ResArc D F') s t w := by
      intro rem
      induction rem with
      | zero =>
        intro k F hF hval hrem
        refine ⟨k, F, hF, hval, ?_⟩
        rintro ⟨w, hw⟩
        obtain ⟨p, ph, pl, pnd, pres, _, _⟩ := dirWalk_to_simple hw
        obtain ⟨F', hF', hval'⟩ := augment_unitFlow hst hF ph pl pnd pres
        have hb := hbound F' hF'
        omega
      | succ rem ih =>
        intro k F hF hval hrem
        by_cases hex : ∃ w, DirWalk (ResArc D F) s t w
        · rcases hex with ⟨w, hw⟩
          obtain ⟨p, ph, pl, pnd, pres, _, _⟩ := dirWalk_to_simple hw
          obtain ⟨F', hF', hval'⟩ := augment_unitFlow hst hF ph pl pnd pres
          exact ih (k + 1) F' hF' (by push_cast; omega) (by omega)
        · exact ⟨k, F, hF, hval, hex⟩
    have hF0 : IsUnitFlow D s t ∅ := ⟨Finset.empty_subset D, fun _ _ _ => rfl⟩
    have hv0 : flowVal (∅ : Finset (V × V)) s = 0 := by simp [flowVal, netOut]
    exact hloop D.card 0 ∅ hF0 hv0 (by omega)
  obtain ⟨k, F, hF, hval, hno_aug⟩ := hex_max
  obtain ⟨P, hP_F, hP_disj⟩ := flow_decompose_edge_disjoint hst k F hF hval
  have hP_D : ∀ i : Fin k, IsSimplePath D s t (P i) := fun i =>
    ⟨(hP_F i).hhead, (hP_F i).hlast, (hP_F i).hnodup, fun e he => hF.hsub ((hP_F i).harcs e he)⟩
  -- Build exact min cut C = {e ∈ D | e.1 ∈ S ∧ e.2 ∉ S} from residual reachable set S!
  let S : Finset V := Finset.univ.filter fun v => ∃ w, DirWalk (ResArc D F) s v w
  have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, [s], .single s⟩
  have htS : t ∉ S := fun h => hno_aug (Finset.mem_filter.mp h).2
  let C : Finset (V × V) := D.filter fun e => e.1 ∈ S ∧ e.2 ∉ S
  have hstep_res : ∀ {a b c : V} {l : List V}, DirWalk (ResArc D F) a b l →
      ResArc D F b c → ∃ l', DirWalk (ResArc D F) a c l' := by
    intro a b c l hwl hbc
    induction hwl with
    | single u' => exact ⟨[u', c], .cons hbc (.single c)⟩
    | cons hab _ ihw =>
      obtain ⟨l', hl'⟩ := ihw hbc
      cases hl' with
      | single => exact ⟨_, .cons hab (.single _)⟩
      | cons h1 h2 => exact ⟨_, .cons hab (.cons h1 h2)⟩
  have hC_eq_Fout : C = F.filter fun e => e.1 ∈ S ∧ e.2 ∉ S := by
    ext ⟨u, v⟩
    simp only [C, Finset.mem_filter]
    constructor
    · rintro ⟨huvD, huS, hv_not⟩
      refine ⟨?_, huS, hv_not⟩
      by_contra huv_notF
      rcases (Finset.mem_filter.mp huS).2 with ⟨w, hw⟩
      obtain ⟨w', hw'⟩ := hstep_res hw (Or.inl ⟨huvD, huv_notF⟩)
      exact hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ v, w', hw'⟩)
    · rintro ⟨huvF, huS, hv_not⟩
      exact ⟨hF.hsub huvF, huS, hv_not⟩
  have hFin_empty : (F.filter fun e => e.1 ∉ S ∧ e.2 ∈ S) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ⟨u, v⟩ hm
    rcases Finset.mem_filter.mp hm with ⟨huvF, hu_not, hvS⟩
    rcases (Finset.mem_filter.mp hvS).2 with ⟨w, hw⟩
    obtain ⟨w', hw'⟩ := hstep_res hw (Or.inr huvF)
    exact hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ u, w', hw'⟩)
  have hC_card : C.card = k := by
    have hcut := unitFlow_cut_identity hF hsS htS
    rw [hval, ← hC_eq_Fout, hFin_empty, Finset.card_empty] at hcut
    omega
  have hC_cut : IsEdgeCut D s t C := by
    refine ⟨Finset.filter_subset _ D, fun p hp => ?_⟩
    obtain ⟨e, he, h1, h2⟩ := simplePath_crosses_cut hp hsS htS
    exact ⟨e, he, Finset.mem_filter.mpr ⟨hp.harcs e he, h1, h2⟩⟩
  -- Weak duality: any m edge-disjoint paths vs any cut C' satisfy m ≤ C'.card!
  have hweak : ∀ (m : ℕ) (Q : Fin m → List V) (C' : Finset (V × V)),
      (∀ i, IsSimplePath D s t (Q i)) →
      (∀ i j, i ≠ j → ∀ e, e ∈ pathArcs (Q i) → e ∉ pathArcs (Q j)) →
      IsEdgeCut D s t C' → m ≤ C'.card := by
    intro m Q C' hQ hQd hC'
    have hhit : ∀ i : Fin m, ∃ e ∈ C', e ∈ pathArcs (Q i) := fun i => by
      obtain ⟨e, he1, he2⟩ := hC'.2 (Q i) (hQ i)
      exact ⟨e, he2, he1⟩
    choose f hfC hfQ using hhit
    have hinj : Set.InjOn f ((Finset.univ : Finset (Fin m)) : Set (Fin m)) := by
      intro i _ j _ heq
      by_contra hne
      exact hQd i j hne (f i) (hfQ i) (heq ▸ hfQ j)
    have hsub : (Finset.univ : Finset (Fin m)).image f ⊆ C' := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact hfC i
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  exact ⟨k, P, C, hP_D, hP_disj, hC_cut, hC_card,
    fun m Q hQ hQd => hC_card ▸ hweak m Q C hQ hQd hC_cut,
    fun C' hC' => hweak k P C' hP_D hP_disj hC'⟩

/-- **Menger's Vertex-Disjoint s-t Paths Theorem (1927)** (proved 100% from scratch via vertex splitting):
    For every finite directed graph `(V, D)` with `s ≠ t` and `(s, t) ∉ D`, there exists `k : ℕ`,
    a family of `k` pairwise internally vertex-disjoint simple `s`-`t` paths, and an `s`-`t` vertex
    separator `X ⊆ V \ {s, t}` of exact size `X.card = k`; moreover, no larger internally
    vertex-disjoint family exists, and every `s`-`t` vertex separator has size `≥ k`. -/
theorem menger_vertex_disjoint_paths (D : Finset (V × V)) {s t : V}
    (hst : s ≠ t) (hno_st : (s, t) ∉ D) :
    ∃ (k : ℕ) (P : Fin k → List V) (X : Finset V),
      (∀ i : Fin k, IsSimplePath D s t (P i)) ∧
      (∀ i j : Fin k, i ≠ j → ∀ v, v ≠ s → v ≠ t → v ∈ P i → v ∉ P j) ∧
      IsVertexSep D s t X ∧
      X.card = k ∧
      (∀ (m : ℕ) (Q : Fin m → List V),
        (∀ i, IsSimplePath D s t (Q i)) →
        (∀ i j, i ≠ j → ∀ v, v ≠ s → v ≠ t → v ∈ Q i → v ∉ Q j) → m ≤ k) ∧
      (∀ X' : Finset V, IsVertexSep D s t X' → k ≤ X'.card) := by
  classical
  -- Construct split digraph D_s on V × Bool:
  -- internal arcs ((v, false), (v, true)) for v ≠ s, t; original arcs ((u, true), (v, false)) for (u, v) ∈ D!
  let D_int : Finset ((V × Bool) × (V × Bool)) :=
    ((Finset.univ : Finset V).filter fun v => v ≠ s ∧ v ≠ t).image fun v => ((v, false), (v, true))
  let D_ext : Finset ((V × Bool) × (V × Bool)) :=
    D.image fun e => ((e.1, true), (e.2, false))
  let Ds : Finset ((V × Bool) × (V × Bool)) := D_int ∪ D_ext
  have hs_ne_t : (s, true) ≠ (t, false) := fun h => by cases h
  obtain ⟨k, Ps, Cs, hPs_simp, hPs_disj, hCs_cut, hCs_card, _, _⟩ :=
    menger_edge_disjoint_paths Ds hs_ne_t
  -- Helper 1: project a simple path in Ds from (s, true) to (t, false) down to a simple path in D from s to t!
  have hproj_path : ∀ q : List (V × Bool), IsSimplePath Ds (s, true) (t, false) q →
      ∃ p : List V, IsSimplePath D s t p ∧
        ∀ v ∈ p, v ≠ s → v ≠ t → ((v, false), (v, true)) ∈ pathArcs q := by
    intro q hq
    -- Every arc in Ds alternates Bool: true → false (D_ext) and false → true (D_int, same vertex)!
    -- So q has the exact alternating structure (s, true) → (v₁, false) → (v₁, true) → ... → (t, false)!
    have hwalk : ∀ (l : List (V × Bool)) (u : V), u ≠ t →
        l.head? = some (u, true) → l.getLast? = some (t, false) → l.Nodup →
        (∀ e ∈ pathArcs l, e ∈ Ds) →
        ∃ p : List V, p.head? = some u ∧ p.getLast? = some t ∧ p.Nodup ∧
          (∀ e ∈ pathArcs p, e ∈ D) ∧
          (∀ v ∈ p, (v, true) ∈ l ∨ v = t) ∧
          (∀ v ∈ p, v ≠ u → v ≠ t → ((v, false), (v, true)) ∈ pathArcs l) := by
      intro l u
      have hlen_ind : ∀ (n : ℕ) (l : List (V × Bool)) (u : V), l.length = n → u ≠ t →
          l.head? = some (u, true) → l.getLast? = some (t, false) → l.Nodup →
          (∀ e ∈ pathArcs l, e ∈ Ds) →
          ∃ p : List V, p.head? = some u ∧ p.getLast? = some t ∧ p.Nodup ∧
            (∀ e ∈ pathArcs p, e ∈ D) ∧
            (∀ v ∈ p, (v, true) ∈ l ∨ v = t) ∧
            (∀ v ∈ p, v ≠ u → v ≠ t → ((v, false), (v, true)) ∈ pathArcs l) := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro l u hln hut hh hl hnd harcs
          cases l with
          | nil => simp at hh
          | cons x rest =>
            have hx : x = (u, true) := Option.some.inj hh
            subst hx
            cases rest with
            | nil => simp at hl
            | cons y rest1 =>
              have hxy_Ds : ((u, true), y) ∈ Ds := harcs _ List.mem_cons_self
              rcases Finset.mem_union.mp hxy_Ds with h_int | h_ext
              · rcases Finset.mem_image.mp h_int with ⟨v, _, heq⟩
                cases heq
              · rcases Finset.mem_image.mp h_ext with ⟨⟨a, b⟩, habD, heq⟩
                rcases Prod.mk.inj heq with ⟨h1, h2⟩
                have hau : a = u := (Prod.mk.inj h1).1
                subst a
                have hy : y = (b, false) := h2.symm
                subst y
                cases rest1 with
                | nil =>
                  have hbt : (b, false) = (t, false) := Option.some.inj (by simpa [List.getLast?_cons_cons] using hl)
                  have hb : b = t := (Prod.mk.inj hbt).1
                  subst b
                  refine ⟨[u, t], rfl, rfl, by simp [hut], ?_, ?_, ?_⟩
                  · intro e he; simp [pathArcs] at he; subst he; exact habD
                  · intro w hw
                    rcases List.mem_cons.mp hw with rfl | hw'
                    · left; simp
                    · right; exact List.mem_singleton.mp hw'
                  · intro w hw hwu hwt
                    rcases List.mem_cons.mp hw with h | hw'
                    · exact (hwu h).elim
                    · exact (hwt (List.mem_singleton.mp hw')).elim
                | cons z rest2 =>
                  have hyz_Ds : ((b, false), z) ∈ Ds := harcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
                  rcases Finset.mem_union.mp hyz_Ds with h_int2 | h_ext2
                  · rcases Finset.mem_image.mp h_int2 with ⟨v, hv_filt, heq2⟩
                    rcases Prod.mk.inj heq2 with ⟨h1', h2'⟩
                    have hvb : v = b := (Prod.mk.inj h1').1
                    subst b
                    have hz : z = (v, true) := h2'.symm
                    subst z
                    have hvt : v ≠ t := (Finset.mem_filter.mp hv_filt).2.2
                    have hhl2 : ((v, true) :: rest2).getLast? = some (t, false) := by
                      simpa [List.getLast?_cons_cons] using hl
                    have hnd2 : ((v, true) :: rest2).Nodup :=
                      (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
                    have harcs2 : ∀ e ∈ pathArcs ((v, true) :: rest2), e ∈ Ds := fun e he =>
                      harcs e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
                    obtain ⟨p', p'h, p'l, p'nd, p'D, p'in, p'arc⟩ :=
                      ih ((v, true) :: rest2).length (by simp [← hln]) ((v, true) :: rest2) v rfl hvt rfl hhl2 hnd2 harcs2
                    cases hp'_eq : p' with
                    | nil => simp [hp'_eq] at p'h
                    | cons v' pr =>
                      have hvv' : v' = v := Option.some.inj (by simpa [hp'_eq] using p'h)
                      subst v'
                      have hu_not_p' : u ∉ v :: pr := by
                        intro hum
                        rcases p'in u (hp'_eq.symm ▸ hum) with hu_in | hut'
                        · exact (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ hu_in)
                        · exact hut hut'
                      refine ⟨u :: v :: pr, rfl, by simpa [List.getLast?_cons_cons, hp'_eq] using p'l,
                        List.nodup_cons.mpr ⟨hu_not_p', hp'_eq ▸ p'nd⟩, ?_, ?_, ?_⟩
                      · intro e he
                        rcases List.mem_cons.mp he with rfl | he'
                        · exact habD
                        · exact p'D e (hp'_eq.symm ▸ he')
                      · intro w hw
                        rcases List.mem_cons.mp hw with rfl | hw'
                        · left; exact List.mem_cons_self
                        · rcases p'in w (hp'_eq.symm ▸ hw') with hw_in | hwt
                          · left; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw_in)
                          · right; exact hwt
                      · intro w hw hwu hwt
                        rcases List.mem_cons.mp hw with rfl | hw'
                        · exact (hwu rfl).elim
                        · by_cases hwv : w = v
                          · subst hwv
                            exact List.mem_cons_of_mem _ List.mem_cons_self
                          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                              (p'arc w (hp'_eq.symm ▸ hw') hwv hwt))
                  · rcases Finset.mem_image.mp h_ext2 with ⟨⟨a', b'⟩, _, heq2⟩
                    cases heq2
      exact hlen_ind l.length l u rfl
    obtain ⟨p, ph, pl, pnd, pD, _, parc⟩ := hwalk q s hst hq.hhead hq.hlast hq.hnodup hq.harcs
    exact ⟨p, ⟨ph, pl, pnd, pD⟩, parc⟩
  -- Helper 2: lift any simple s-t path p in D to a simple (s, true)-(t, false) path in Ds!
  have hlift_path : ∀ p : List V, IsSimplePath D s t p →
      ∃ q : List (V × Bool), IsSimplePath Ds (s, true) (t, false) q ∧
        (∀ e ∈ pathArcs q,
          (∃ v ∈ p, v ≠ s ∧ v ≠ t ∧ e = ((v, false), (v, true))) ∨
          (∃ a b, (a, b) ∈ pathArcs p ∧ e = ((a, true), (b, false)))) := by
    intro p hp
    have haux : ∀ (l : List V) (u : V), u ≠ t → l.head? = some u → l.getLast? = some t → l.Nodup →
        (∀ e ∈ pathArcs l, e ∈ D) → (∀ w ∈ l, w ≠ u → w ≠ t → w ≠ s) →
        ∃ q : List (V × Bool), q.head? = some (u, true) ∧ q.getLast? = some (t, false) ∧ q.Nodup ∧
          (∀ e ∈ pathArcs q, e ∈ Ds) ∧
          (∀ x ∈ q, x.1 ∈ l ∧ (x.1 = u → x = (u, true))) ∧
          (∀ e ∈ pathArcs q,
            (∃ v ∈ l, v ≠ u ∧ v ≠ t ∧ e = ((v, false), (v, true))) ∨
            (∃ a b, (a, b) ∈ pathArcs l ∧ e = ((a, true), (b, false)))) := by
      intro l
      induction l with
      | nil => intro _ _ h; simp at h
      | cons u rest ih =>
        intro u' hut hh hl hnd harcs hnos
        have huu' : u = u' := Option.some.inj hh
        subst huu'
        cases rest with
        | nil =>
          have h : u = t := Option.some.inj hl
          exact (hut h).elim
        | cons v rest' =>
          have huvD : (u, v) ∈ D := harcs _ List.mem_cons_self
          have huv_Ds : ((u, true), (v, false)) ∈ Ds :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u, v), huvD, rfl⟩)
          have hu_not_tl : u ∉ v :: rest' := (List.nodup_cons.mp hnd).1
          cases rest' with
          | nil =>
            have hvt : v = t := Option.some.inj (by simpa [List.getLast?_cons_cons] using hl)
            subst v
            refine ⟨[(u, true), (t, false)], rfl, rfl, by simp, ?_, ?_, ?_⟩
            · intro e he; simp [pathArcs] at he; subst he; exact huv_Ds
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact ⟨List.mem_cons_self, fun _ => rfl⟩
              · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, fun h => (hut h.symm).elim⟩
            · intro e he; simp [pathArcs] at he; subst he
              right; exact ⟨u, t, List.mem_cons_self, rfl⟩
          | cons w rest'' =>
            have hv_ne_t : v ≠ t := by
              intro hvt
              have ht_in : t ∈ w :: rest'' := by
                have hgl : (w :: rest'').getLast? = some t := by
                  simpa [List.getLast?_cons_cons] using hl
                exact List.mem_of_getLast? hgl
              have hnd_v := List.nodup_cons.mp (List.nodup_cons.mp hnd).2
              exact hnd_v.1 (hvt ▸ ht_in)
            have hv_ne_u : v ≠ u := fun h => hu_not_tl (h ▸ List.mem_cons_self)
            have hv_ne_s : v ≠ s := hnos v (List.mem_cons_of_mem _ List.mem_cons_self) hv_ne_u hv_ne_t
            have hvv_Ds : ((v, false), (v, true)) ∈ Ds :=
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ne_s, hv_ne_t⟩, rfl⟩)
            have hhl' : (v :: w :: rest'').getLast? = some t := by simpa [List.getLast?_cons_cons] using hl
            have hnd' : (v :: w :: rest'').Nodup := (List.nodup_cons.mp hnd).2
            have harcs' : ∀ e ∈ pathArcs (v :: w :: rest''), e ∈ D := fun e he => harcs e (List.mem_cons_of_mem _ he)
            have hnos' : ∀ z ∈ v :: w :: rest'', z ≠ v → z ≠ t → z ≠ s := fun z hz hzv hzt =>
              hnos z (List.mem_cons_of_mem _ hz) (fun hzu => hu_not_tl (hzu ▸ hz)) hzt
            obtain ⟨q', q'h, q'l, q'nd, q'Ds, q'in, q'arc⟩ := ih v hv_ne_t rfl hhl' hnd' harcs' hnos'
            cases hq'_eq : q' with
            | nil => simp [hq'_eq] at q'h
            | cons x' qr =>
              have hx' : x' = (v, true) := Option.some.inj (by simpa [hq'_eq] using q'h)
              subst hx'
              have hvf_not_q' : (v, false) ∉ (v, true) :: qr := by
                intro hm
                have := (q'in (v, false) (hq'_eq.symm ▸ hm)).2 rfl
                cases this
              have hut_not_tl : (u, true) ∉ (v, false) :: (v, true) :: qr := by
                intro hm
                rcases List.mem_cons.mp hm with heq | hm'
                · cases heq
                · exact hu_not_tl (q'in (u, true) (hq'_eq.symm ▸ hm')).1
              refine ⟨(u, true) :: (v, false) :: (v, true) :: qr, rfl, ?_, ?_, ?_, ?_, ?_⟩
              · simpa [List.getLast?_cons_cons, hq'_eq] using q'l
              · exact List.nodup_cons.mpr ⟨hut_not_tl, List.nodup_cons.mpr ⟨hvf_not_q', hq'_eq ▸ q'nd⟩⟩
              · intro e he
                rcases List.mem_cons.mp he with rfl | he1
                · exact huv_Ds
                · rcases List.mem_cons.mp he1 with rfl | he2
                  · exact hvv_Ds
                  · exact q'Ds e (hq'_eq.symm ▸ he2)
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx1
                · exact ⟨List.mem_cons_self, fun _ => rfl⟩
                · rcases List.mem_cons.mp hx1 with rfl | hx2
                  · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, fun h => (hv_ne_u h).elim⟩
                  · have hxin := (q'in x (hq'_eq.symm ▸ hx2)).1
                    exact ⟨List.mem_cons_of_mem _ hxin, fun h => (hu_not_tl (h ▸ hxin)).elim⟩
              · intro e he
                rcases List.mem_cons.mp he with rfl | he1
                · right; exact ⟨u, v, List.mem_cons_self, rfl⟩
                · rcases List.mem_cons.mp he1 with rfl | he2
                  · left; exact ⟨v, List.mem_cons_of_mem _ List.mem_cons_self, hv_ne_u, hv_ne_t, rfl⟩
                  · rcases q'arc e (hq'_eq.symm ▸ he2) with ⟨z, hz, _, hzt, rfl⟩ | ⟨a, b, hab, rfl⟩
                    · left; exact ⟨z, List.mem_cons_of_mem _ hz, fun hzu => hu_not_tl (hzu ▸ hz), hzt, rfl⟩
                    · right; exact ⟨a, b, List.mem_cons_of_mem _ hab, rfl⟩
    obtain ⟨q, qh, ql, qnd, qDs, _, qarc⟩ := haux p s hst hp.hhead hp.hlast hp.hnodup hp.harcs (fun _ _ h _ => h)
    exact ⟨q, ⟨qh, ql, qnd, qDs⟩, qarc⟩
  -- Project k edge-disjoint paths Ps in Ds to k internally vertex-disjoint paths P in D!
  choose P hP_simp hP_arc using fun i : Fin k => hproj_path (Ps i) (hPs_simp i)
  have hP_vdisj : ∀ i j : Fin k, i ≠ j → ∀ v, v ≠ s → v ≠ t → v ∈ P i → v ∉ P j := by
    intro i j hij v hvs hvt hvi hvj
    exact hPs_disj i j hij ((v, false), (v, true)) (hP_arc i v hvi hvs hvt) (hP_arc j v hvj hvs hvt)
  -- Project edge cut Cs of Ds to vertex separator X of size ≤ k!
  let sepVert : ((V × Bool) × (V × Bool)) → Option V := fun e =>
    if e.1.1 ≠ s ∧ e.1.1 ≠ t then some e.1.1
    else if e.2.1 ≠ s ∧ e.2.1 ≠ t then some e.2.1
    else none
  let sepSet : ((V × Bool) × (V × Bool)) → Finset V := fun e =>
    match sepVert e with | some v => {v} | none => ∅
  let X : Finset V := Cs.biUnion sepSet
  have hX_card_le : X.card ≤ Cs.card := by
    calc X.card ≤ ∑ e ∈ Cs, (sepSet e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ Cs, 1 := Finset.sum_le_sum fun e _ => by
          dsimp only [sepSet]
          cases sepVert e <;> simp
      _ = Cs.card := by simp
  have hX_sep : IsVertexSep D s t X := by
    refine ⟨?_, ?_, ?_⟩
    · intro hsX
      rcases Finset.mem_biUnion.mp hsX with ⟨e, _, he⟩
      dsimp only [sepSet, sepVert] at he
      split_ifs at he with h1 h2
      · simp at he; exact h1.1 he.symm
      · simp at he; exact h2.1 he.symm
      · simp at he
    · intro htX
      rcases Finset.mem_biUnion.mp htX with ⟨e, _, he⟩
      dsimp only [sepSet, sepVert] at he
      split_ifs at he with h1 h2
      · simp at he; exact h1.2 he.symm
      · simp at he; exact h2.2 he.symm
      · simp at he
    · intro p hp
      obtain ⟨q, hq_simp, hq_arc⟩ := hlift_path p hp
      obtain ⟨e, heq, heC⟩ := hCs_cut.2 q hq_simp
      rcases hq_arc e heq with ⟨v, hvp, hvs, hvt, rfl⟩ | ⟨a, b, habp, rfl⟩
      · refine ⟨v, hvp, Finset.mem_biUnion.mpr ⟨((v, false), (v, true)), heC, ?_⟩⟩
        simp [sepSet, sepVert, hvs, hvt]
      · have hap : a ∈ p := (pathArcs_mem_verts habp).1
        have hbp : b ∈ p := (pathArcs_mem_verts habp).2
        have habD : (a, b) ∈ D := hp.harcs (a, b) habp
        by_cases ha : a ≠ s ∧ a ≠ t
        · refine ⟨a, hap, Finset.mem_biUnion.mpr ⟨((a, true), (b, false)), heC, ?_⟩⟩
          simp [sepSet, sepVert, ha.1, ha.2]
        · by_cases hb : b ≠ s ∧ b ≠ t
          · refine ⟨b, hbp, Finset.mem_biUnion.mpr ⟨((a, true), (b, false)), heC, ?_⟩⟩
            simp [sepSet, sepVert, ha, hb.1, hb.2]
          · -- Impossible! Both a, b ∈ {s, t} on a simple s-t path forces a = s, b = t (contradicting (s, t) ∉ D)!
            exfalso
            have hab_ne : a ≠ b := by
              have haux : ∀ (l : List V), l.Nodup → ∀ {x y}, (x, y) ∈ pathArcs l → x ≠ y := by
                intro l; induction l with
                | nil => intro _ _ _ h; simp [pathArcs] at h
                | cons x xs ihl =>
                  cases xs with
                  | nil => intro _ _ _ h; simp [pathArcs] at h
                  | cons y ys =>
                    intro hnd x' y' hxy
                    rcases List.mem_cons.mp hxy with heq | htl
                    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                      exact fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
                    · exact ihl (List.nodup_cons.mp hnd).2 htl
              exact haux p hp.hnodup habp
            have hno_ts : (t, s) ∉ pathArcs p := by
              -- In a Nodup list with head = s and last = t, t can have NO outgoing arc!
              have haux : ∀ (l : List V), l.getLast? = some t → l.Nodup → ∀ y, (t, y) ∉ pathArcs l := by
                intro l; induction l with
                | nil => intro _ _ _ h; simp [pathArcs] at h
                | cons x xs ihl =>
                  cases xs with
                  | nil => intro _ _ _ h; simp [pathArcs] at h
                  | cons y ys =>
                    intro hl hnd z hz
                    have hhl' : (y :: ys).getLast? = some t := by simpa [List.getLast?_cons_cons] using hl
                    rcases List.mem_cons.mp hz with heq | htl
                    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                      exact (List.nodup_cons.mp hnd).1 (List.mem_of_getLast? hhl')
                    · exact ihl hhl' (List.nodup_cons.mp hnd).2 z htl
              exact haux p hp.hlast hp.hnodup s
            have ha_st : a = s ∨ a = t := by tauto
            have hb_st : b = s ∨ b = t := by tauto
            rcases ha_st with rfl | rfl <;> rcases hb_st with rfl | rfl
            · exact hab_ne rfl
            · exact hno_st habD
            · exact hno_ts habp
            · exact hab_ne rfl
  -- Weak duality: any m internally vertex-disjoint s-t paths vs any separator X' satisfy m ≤ X'.card!
  have hweak : ∀ (m : ℕ) (Q : Fin m → List V) (X' : Finset V),
      (∀ i, IsSimplePath D s t (Q i)) →
      (∀ i j, i ≠ j → ∀ v, v ≠ s → v ≠ t → v ∈ Q i → v ∉ Q j) →
      IsVertexSep D s t X' → m ≤ X'.card := by
    intro m Q X' hQ hQd hX'
    have hhit : ∀ i : Fin m, ∃ v ∈ X', v ∈ Q i := fun i => by
      obtain ⟨v, hvQ, hvX⟩ := hX'.2.2 (Q i) (hQ i)
      exact ⟨v, hvX, hvQ⟩
    choose f hfX hfQ using hhit
    have hinj : Set.InjOn f ((Finset.univ : Finset (Fin m)) : Set (Fin m)) := by
      intro i _ j _ heq
      by_contra hne
      have hfs : f i ≠ s := fun h => hX'.1 (h ▸ hfX i)
      have hft : f i ≠ t := fun h => hX'.2.1 (h ▸ hfX i)
      exact hQd i j hne (f i) hfs hft (hfQ i) (heq ▸ hfQ j)
    have hsub : (Finset.univ : Finset (Fin m)).image f ⊆ X' := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact hfX i
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hX_ge : k ≤ X.card := hweak k P X hP_simp hP_vdisj hX_sep
  have hX_card : X.card = k := by omega
  exact ⟨k, P, X, hP_simp, hP_vdisj, hX_sep, hX_card,
    fun m Q hQ hQd => hX_card ▸ hweak m Q X hQ hQd hX_sep,
    fun X' hX' => hweak k P X' hP_simp hP_vdisj hX'⟩

end MengerTheorem
