import Mathlib

/-!
# Kruskal's Minimum Spanning Tree Cut-Property, Cycle-Property, & Uniqueness Theorem (1956)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `tree_edge_exchange`: **Fundamental Spanning-Tree Exchange Lemma** — deleting an edge `e' = s(x, y)`
   from a spanning tree `T` partitions `V` into two connected components (`T_del.Reachable x ·` and
   `T_del.Reachable y ·`), and adding any crossing edge `e = s(u, v)` yields a new spanning tree
   `T' = T.deleteEdges {e'} ⊔ SimpleGraph.fromEdgeSet {e}` with exact weight
   `treeWeight w T' = treeWeight w T + w e - w e'`.
2. `kruskal_mst_cut_property`: **MST Cut Property (1956)** — if `e = s(u, v) ∈ G.edgeSet` is a
   minimum-weight edge crossing a vertex cut `S` (`u ∈ S, v ∉ S`), then every spanning tree `T ≤ G`
   can be converted into a spanning tree `T' ≤ G` containing `e` with `treeWeight w T' ≤ treeWeight w T`
   (and strictly smaller if `e` is the strictly lightest crossing edge, forcing EVERY MST of `G` to
   contain `e`!).
3. `kruskal_mst_cycle_property`: **MST Cycle Property (1956)** — if `e = s(u, v) ∈ G.edgeSet` is
   strictly heavier than every other edge along some `G`-walk from `u` to `v` avoiding `e`, then
   NO minimum spanning tree of `G` can contain `e`.
4. `kruskal_unique_mst_of_distinct_weights`: **MST Uniqueness Theorem** — if edge weights `w` are
   injective on `G.edgeSet`, then any two minimum spanning trees `T₁, T₂ ≤ G` are equal (`T₁ = T₂`).
-/

namespace KruskalMST

open Finset SimpleGraph
open scoped Classical

noncomputable section

/-- Total edge weight of a finite simple graph `T` under `w : Sym2 V → ℝ`. -/
def graphWeight {V : Type*} [Fintype V] (w : Sym2 V → ℝ) (T : SimpleGraph V) : ℝ :=
  ∑ e ∈ T.edgeFinset, w e

/-- `T` is a minimum spanning tree of `G` with respect to edge weights `w`. -/
def IsMST {V : Type*} [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsTree ∧ ∀ T' : SimpleGraph V, T' ≤ G → T'.IsTree → graphWeight w T ≤ graphWeight w T'

/-- Edge `e` crosses the vertex cut `S : Set V`. -/
def CrossesCut {V : Type*} (S : Set V) (e : Sym2 V) : Prop :=
  ∃ a b : V, e = s(a, b) ∧ a ∈ S ∧ b ∉ S

private lemma lift_walk_le {V : Type*} {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) {a b : V}
    (p : H₁.Walk a b) : ∃ q : H₂.Walk a b, q.edges = p.edges ∧ q.support = p.support := by
  induction p with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | @cons u v w huv rest ih =>
    obtain ⟨q, hqe, hqs⟩ := ih
    exact ⟨.cons (hle huv) q, by simp [hqe], by simp [hqs]⟩

private lemma walk_in_deleteEdges {V : Type*} {H : SimpleGraph V} {D : Set (Sym2 V)} {a b : V}
    (p : H.Walk a b) (havoid : ∀ e ∈ p.edges, e ∉ D) :
    ∃ q : (H.deleteEdges D).Walk a b, q.edges = p.edges := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons u v w huv rest ih =>
    have hhead : s(u, v) ∉ D := havoid s(u, v) (by simp)
    have htail : ∀ e ∈ rest.edges, e ∉ D := fun e he => havoid e (by simp [he])
    obtain ⟨q, hqe⟩ := ih htail
    have hadj : (H.deleteEdges D).Adj u v := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨huv, hhead⟩
    exact ⟨.cons hadj q, by simp [hqe]⟩

private lemma delete_tree_edge_not_reachable {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} (hxy : T.Adj x y) :
    ¬ (T.deleteEdges {s(x, y)}).Reachable x y := by
  rintro ⟨p⟩
  let q := p.toPath
  have hsub : q.1.edges ⊆ p.edges := SimpleGraph.Walk.edges_toPath_subset_edges p
  have hnot_mem : s(x, y) ∉ q.1.edges := by
    intro hmem
    have hp_mem : s(x, y) ∈ p.edges := hsub hmem
    have h_in_del : s(x, y) ∈ (T.deleteEdges {s(x, y)}).edgeSet :=
      SimpleGraph.Walk.edges_subset_edgeSet p hp_mem
    simp [SimpleGraph.edgeSet_deleteEdges] at h_in_del
  obtain ⟨r, hre, hrs⟩ := lift_walk_le (SimpleGraph.deleteEdges_le {s(x, y)}) q.1
  have hr_path : r.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hrs]
    exact q.2.support_nodup
  have hnot_r : s(y, x) ∉ r.edges := by
    intro hm
    rw [hre] at hm
    have heq : s(y, x) = s(x, y) := Sym2.eq_swap
    rw [heq] at hm
    exact hnot_mem hm
  have hcyc : (SimpleGraph.Walk.cons hxy.symm r).IsCycle :=
    ⟨⟨⟨List.nodup_cons.mpr ⟨hnot_r, hr_path.edges_nodup⟩⟩, fun h => by cases h⟩,
     hr_path.support_nodup⟩
  exact hT.isAcyclic (SimpleGraph.Walk.cons hxy.symm r) hcyc

private lemma delete_tree_edge_two_components {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} (z : V) :
    (T.deleteEdges {s(x, y)}).Reachable x z ∨ (T.deleteEdges {s(x, y)}).Reachable y z := by
  have hgen : ∀ {u w : V} (p : T.Walk u w),
      ((T.deleteEdges {s(x, y)}).Reachable x w ∨ (T.deleteEdges {s(x, y)}).Reachable y w) →
      ((T.deleteEdges {s(x, y)}).Reachable x u ∨ (T.deleteEdges {s(x, y)}).Reachable y u) := by
    intro u w p
    induction p with
    | nil => intro h; exact h
    | @cons a b c hab rest ih =>
      intro hw
      by_cases he : s(a, b) = s(x, y)
      · have hmem : a ∈ s(x, y) := by rw [← he]; exact Sym2.mem_mk_left a b
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · left; exact SimpleGraph.Reachable.refl a
        · right; exact SimpleGraph.Reachable.refl a
      · have hadj : (T.deleteEdges {s(x, y)}).Adj a b := by
          rw [SimpleGraph.deleteEdges_adj]
          exact ⟨hab, by simpa using he⟩
        rcases ih hw with hxb | hyb
        · left; exact hxb.trans hadj.symm.reachable
        · right; exact hyb.trans hadj.symm.reachable
  obtain ⟨p⟩ := hT.1 z x
  exact hgen p (Or.inl (SimpleGraph.Reachable.refl x))

private lemma walk_crosses_partition {V : Type*} {H : SimpleGraph V} (P : V → Prop) {a b : V}
    (p : H.Walk a b) (ha : P a) (hb : ¬ P b) :
    ∃ u v : V, s(u, v) ∈ p.edges ∧ H.Adj u v ∧ P u ∧ ¬ P v := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons x y z hxy rest ih =>
    by_cases hy : P y
    · obtain ⟨u, v, hmem, hadj, hu, hv⟩ := ih hy hb
      exact ⟨u, v, by simp [hmem], hadj, hu, hv⟩
    · exact ⟨x, y, by simp, hxy, ha, hy⟩

private lemma path_splits_at_edge {V : Type*} {T : SimpleGraph V} {u v x y : V}
    (p : T.Walk u v) (hp : p.IsPath) (he : s(x, y) ∈ p.edges) :
    ((T.deleteEdges {s(x, y)}).Reachable x u ∧ (T.deleteEdges {s(x, y)}).Reachable y v) ∨
    ((T.deleteEdges {s(x, y)}).Reachable y u ∧ (T.deleteEdges {s(x, y)}).Reachable x v) := by
  have hnd : p.edges.Nodup := hp.edges_nodup
  induction p with
  | nil => simp at he
  | @cons a b c hab rest ih =>
    have htail_path : rest.IsPath := hp.of_cons
    have hhead_not_tail : s(a, b) ∉ rest.edges := (List.nodup_cons.mp hnd).1
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | hmem_rest
    · -- First edge s(a, b) = s(x, y), and rest avoids s(x, y)
      have hrest_avoid : ∀ e ∈ rest.edges, e ∉ ({s(x, y)} : Set (Sym2 V)) := by
        intro e he_r hsing
        rw [Set.mem_singleton_iff] at hsing
        subst hsing
        exact hhead_not_tail (heq.symm ▸ he_r)
      obtain ⟨q, _⟩ := walk_in_deleteEdges rest hrest_avoid
      have hab_eq : (a = x ∧ b = y) ∨ (a = y ∧ b = x) := Sym2.eq_iff.mp heq.symm
      rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨SimpleGraph.Reachable.refl a, ⟨q⟩⟩
      · right; exact ⟨SimpleGraph.Reachable.refl a, ⟨q⟩⟩
    · have hne : s(a, b) ≠ s(x, y) := fun h => hhead_not_tail (h ▸ hmem_rest)
      have hadj_del : (T.deleteEdges {s(x, y)}).Adj a b := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hab, by simpa using hne⟩
      rcases ih htail_path hmem_rest (List.nodup_cons.mp hnd).2 with ⟨hxb, hyc⟩ | ⟨hyb, hxc⟩
      · left; exact ⟨hxb.trans hadj_del.symm.reachable, hyc⟩
      · right; exact ⟨hyb.trans hadj_del.symm.reachable, hxc⟩

/-- **Fundamental Spanning-Tree Exchange Lemma (100% from scratch)**:
    Deleting edge `e' = s(x, y)` from a spanning tree `T` and adding edge `e = s(u, v)` (`u ≠ v`,
    `¬ T.Adj u v`) connecting the two resulting components produces a spanning tree `T'` with exact
    edge weight `graphWeight w T' = graphWeight w T + w s(u, v) - w s(x, y)`. -/
theorem tree_edge_exchange {V : Type*} [Fintype V]
    (w : Sym2 V → ℝ) (T : SimpleGraph V) (hT : T.IsTree)
    {x y u v : V} (hxy : T.Adj x y) (huv_ne : u ≠ v) (huv_not : ¬ T.Adj u v)
    (hsep : ((T.deleteEdges {s(x, y)}).Reachable x u ∧ (T.deleteEdges {s(x, y)}).Reachable y v) ∨
            ((T.deleteEdges {s(x, y)}).Reachable y u ∧ (T.deleteEdges {s(x, y)}).Reachable x v)) :
    let T' : SimpleGraph V := T.deleteEdges {s(x, y)} ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
    T'.IsTree ∧
    T'.Adj u v ∧
    graphWeight w T' = graphWeight w T + w s(u, v) - w s(x, y) := by
  intro T'
  let Tdel : SimpleGraph V := T.deleteEdges {s(x, y)}
  have hTdel_le : Tdel ≤ T' := le_sup_left
  have hT'_uv : T'.Adj u v := by
    right
    simp [SimpleGraph.fromEdgeSet_adj, huv_ne]
  have hnot_xy : ¬ Tdel.Reachable x y := delete_tree_edge_not_reachable hT hxy
  have hnot_uv : ¬ Tdel.Reachable u v := by
    intro huv_r
    rcases hsep with ⟨hxu, hyv⟩ | ⟨hyu, hxv⟩
    · exact hnot_xy ((hxu.trans huv_r).trans hyv.symm)
    · exact hnot_xy ((hxv.trans huv_r.symm).trans hyu.symm)
  have hconn : T'.Connected := by
    have hne : Nonempty V := ⟨x⟩
    have hxy_T' : T'.Reachable x y := by
      rcases hsep with ⟨hxu, hyv⟩ | ⟨hyu, hxv⟩
      · exact ((hxu.mono hTdel_le).trans hT'_uv.reachable).trans (hyv.mono hTdel_le).symm
      · exact ((hxv.mono hTdel_le).trans hT'_uv.symm.reachable).trans (hyu.mono hTdel_le).symm
    refine ⟨fun a b => ?_⟩
    have hxa : T'.Reachable x a := by
      rcases delete_tree_edge_two_components hT (x := x) (y := y) a with h1 | h2
      · exact h1.mono hTdel_le
      · exact hxy_T'.trans (h2.mono hTdel_le)
    have hxb : T'.Reachable x b := by
      rcases delete_tree_edge_two_components hT (x := x) (y := y) b with h1 | h2
      · exact h1.mono hTdel_le
      · exact hxy_T'.trans (h2.mono hTdel_le)
    exact hxa.symm.trans hxb
  have hacyc : T'.IsAcyclic := by
    intro a c hc
    by_cases huv_in : s(u, v) ∈ c.edges
    · -- Any edge in c not equal to s(u, v) lies in Tdel; split c at s(u, v) to get a Tdel-walk u..v!
      have hnd_edges : c.edges.Nodup := hc.edges_nodup
      -- Find a walk in Tdel between u and v by rotating c to the edge s(u, v)
      have hstep_in_del : ∀ {p q : V}, T'.Adj p q → s(p, q) ≠ s(u, v) → Tdel.Adj p q := by
        intro p q hpq hne
        rcases hpq with h1 | h2
        · exact h1
        · rw [SimpleGraph.fromEdgeSet_adj] at h2
          exact (hne (Set.mem_singleton_iff.mp h2.1)).elim
      -- Induct on any closed walk? Even cleaner: take u ∈ c.support, rotate c to start at u!
      -- Wait: if s(u, v) ∈ c.edges, split c = pref ++ edge(u,v or v,u) ++ suf!
      have hsplit : ∀ {a b : V} (w : T'.Walk a b), w.edges.Nodup → s(u, v) ∈ w.edges →
          (Tdel.Reachable a u ∧ Tdel.Reachable v b) ∨ (Tdel.Reachable a v ∧ Tdel.Reachable u b) := by
        intro a b w
        induction w with
        | nil => intro _ hm; simp at hm
        | @cons p q r hpq rest ih =>
          intro hnd hm
          have hnot_rest : s(p, q) ∉ rest.edges := (List.nodup_cons.mp hnd).1
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hm
          rcases hm with heq | hm_rest
          · have hrest_del : ∀ e ∈ rest.edges, e ∉ ({s(u, v)} : Set (Sym2 V)) := by
              intro e he hsing
              rw [Set.mem_singleton_iff] at hsing
              rw [hsing, heq] at he
              exact hnot_rest he
            have hrest_Tdel : Tdel.Reachable q r := by
              clear ih hnd hnot_rest heq hpq
              induction rest with
              | nil => exact SimpleGraph.Reachable.refl _
              | @cons p' q' r' hpq' rest' ihr =>
                have hne' : s(p', q') ≠ s(u, v) := fun h => hrest_del s(p', q') (by simp) (by simp [h])
                have hdel' : Tdel.Adj p' q' := hstep_in_del hpq' hne'
                exact hdel'.reachable.trans (ihr fun e he => hrest_del e (by simp [he]))
            rcases Sym2.eq_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · left; exact ⟨SimpleGraph.Reachable.refl p, hrest_Tdel⟩
            · right; exact ⟨SimpleGraph.Reachable.refl p, hrest_Tdel⟩
          · have hne : s(p, q) ≠ s(u, v) := fun h => hnot_rest (h ▸ hm_rest)
            have hdel : Tdel.Adj p q := hstep_in_del hpq hne
            rcases ih (List.nodup_cons.mp hnd).2 hm_rest with ⟨hqu, hvr⟩ | ⟨hqv, hur⟩
            · left; exact ⟨hdel.reachable.trans hqu, hvr⟩
            · right; exact ⟨hdel.reachable.trans hqv, hur⟩
      rcases hsplit c hnd_edges huv_in with ⟨hau, hva⟩ | ⟨hav, hua⟩
      · exact hnot_uv (hau.symm.trans hva.symm)
      · exact hnot_uv (hua.trans hav)
    · -- Every edge of c lies in Tdel ≤ T, giving a cycle in T!
      have hc_T : ∃ cT : T.Walk a a, cT.edges = c.edges ∧ cT.support = c.support := by
        have hstep_T : ∀ {p q : V}, T'.Adj p q → s(p, q) ≠ s(u, v) → T.Adj p q := by
          intro p q hpq hne
          rcases hpq with h1 | h2
          · exact (SimpleGraph.deleteEdges_adj.mp h1).1
          · rw [SimpleGraph.fromEdgeSet_adj] at h2
            exact (hne (Set.mem_singleton_iff.mp h2.1)).elim
        have hlift : ∀ {p q : V} (w : T'.Walk p q), s(u, v) ∉ w.edges →
            ∃ wT : T.Walk p q, wT.edges = w.edges ∧ wT.support = w.support := by
          intro p q w
          induction w with
          | nil => intro _; exact ⟨.nil, rfl, rfl⟩
          | @cons p' q' r' hpq' rest ih =>
            intro hnot
            have hne : s(p', q') ≠ s(u, v) := fun h => hnot (by simp [h])
            obtain ⟨wT, hwe, hws⟩ := ih (fun h => hnot (by simp [h]))
            exact ⟨.cons (hstep_T hpq' hne) wT, by simp [hwe], by simp [hws]⟩
        exact hlift c huv_in
      obtain ⟨cT, hce, hcs⟩ := hc_T
      have hcT_cyc : cT.IsCycle := by
        refine ⟨⟨⟨by rw [hce]; exact hc.edges_nodup⟩, ?_⟩, by rw [hcs]; exact hc.support_nodup⟩
        intro hnil
        have h0 : c.edges = [] := by rw [← hce, hnil]; rfl
        cases c with
        | nil => exact hc.ne_nil rfl
        | cons _ _ => simp at h0
      exact hT.isAcyclic cT hcT_cyc
  have hxy_mem : s(x, y) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
  have huv_not_mem : s(u, v) ∉ T.edgeFinset.erase s(x, y) := fun h =>
    huv_not (SimpleGraph.mem_edgeFinset.mp (Finset.mem_erase.mp h).2)
  have hwt : graphWeight w T' = graphWeight w T + w s(u, v) - w s(x, y) := by
    unfold graphWeight
    trans (∑ e ∈ insert s(u, v) (T.edgeFinset.erase s(x, y)), w e)
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext e
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_erase, T',
        SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_deleteEdges, SimpleGraph.edgeSet_fromEdgeSet,
        Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨heT, hne⟩ | ⟨rfl, _⟩)
        · right; exact ⟨hne, heT⟩
        · left; rfl
      · rintro (rfl | ⟨hne, heT⟩)
        · right; exact ⟨rfl, by simpa using huv_ne⟩
        · left; exact ⟨heT, hne⟩
    · rw [Finset.sum_insert huv_not_mem]
      have hsum := Finset.add_sum_erase T.edgeFinset w hxy_mem
      linarith
  exact ⟨⟨hconn, hacyc⟩, hT'_uv, hwt⟩

/-- **Kruskal's MST Cut Property (1956)** (proved 100% from scratch):
    1. If `e = s(u, v) ∈ G.edgeSet` is a minimum-weight edge crossing a vertex cut `S`, then any
       spanning tree `T ≤ G` can be transformed into a spanning tree `T' ≤ G` containing `e` with
       `graphWeight w T' ≤ graphWeight w T`.
    2. If `e` is STRICTLY lighter than every other edge of `G` crossing `S`, then EVERY minimum
       spanning tree of `G` MUST contain `e`! -/
theorem kruskal_mst_cut_property {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Set V)
    {u v : V} (huv : G.Adj u v) (huS : u ∈ S) (hvS : v ∉ S) :
    ((∀ a b : V, G.Adj a b → a ∈ S → b ∉ S → w s(u, v) ≤ w s(a, b)) →
      ∀ T : SimpleGraph V, T ≤ G → T.IsTree →
        ∃ T' : SimpleGraph V, T' ≤ G ∧ T'.IsTree ∧ T'.Adj u v ∧ graphWeight w T' ≤ graphWeight w T) ∧
    ((∀ a b : V, G.Adj a b → a ∈ S → b ∉ S → s(a, b) ≠ s(u, v) → w s(u, v) < w s(a, b)) →
      ∀ T : SimpleGraph V, IsMST G w T → T.Adj u v) := by
  have hswap : ∀ (T : SimpleGraph V), T ≤ G → T.IsTree → ¬ T.Adj u v →
      ∃ (x y : V) (T' : SimpleGraph V),
        T.Adj x y ∧ G.Adj x y ∧ x ∈ S ∧ y ∉ S ∧ s(x, y) ≠ s(u, v) ∧
        T' ≤ G ∧ T'.IsTree ∧ T'.Adj u v ∧
        graphWeight w T' = graphWeight w T + w s(u, v) - w s(x, y) := by
    intro T hTG hT hnot
    obtain ⟨q⟩ := hT.1 u v
    let p := q.toPath
    obtain ⟨x, y, hmem, hTxy, hxS, hyS⟩ := walk_crosses_partition (· ∈ S) p.1 huS hvS
    have hsep := path_splits_at_edge p.1 p.2 hmem
    have hGxy : G.Adj x y := hTG hTxy
    have hne : s(x, y) ≠ s(u, v) := fun heq => by
      have : T.Adj u v := by
        have h1 : s(u, v) ∈ T.edgeSet := heq ▸ hTxy
        exact h1
      exact hnot this
    obtain ⟨hT'_tree, hT'_uv, hwt⟩ :=
      tree_edge_exchange w T hT hTxy (G.ne_of_adj huv) hnot hsep
    refine ⟨x, y, T.deleteEdges {s(x, y)} ⊔ SimpleGraph.fromEdgeSet {s(u, v)},
      hTxy, hGxy, hxS, hyS, hne, ?_, hT'_tree, hT'_uv, hwt⟩
    refine sup_le (le_trans (SimpleGraph.deleteEdges_le _) hTG) ?_
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hab.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv
    · exact huv.symm
  constructor
  · intro hmin T hTG hT
    by_cases hadj : T.Adj u v
    · exact ⟨T, hTG, hT, hadj, le_rfl⟩
    · obtain ⟨x, y, T', _, hGxy, hxS, hyS, _, hT'G, hT'tree, hT'uv, hwt⟩ := hswap T hTG hT hadj
      have hle : w s(u, v) ≤ w s(x, y) := hmin x y hGxy hxS hyS
      exact ⟨T', hT'G, hT'tree, hT'uv, by linarith⟩
  · intro hstrict T hMST
    by_contra hnot
    obtain ⟨x, y, T', _, hGxy, hxS, hyS, hne, hT'G, hT'tree, _, hwt⟩ := hswap T hMST.1 hMST.2.1 hnot
    have hlt : w s(u, v) < w s(x, y) := hstrict x y hGxy hxS hyS hne
    have hopt : graphWeight w T ≤ graphWeight w T' := hMST.2.2 T' hT'G hT'tree
    linarith

/-- **Kruskal's MST Cycle Property (1956)** (proved 100% from scratch):
    If `e = s(u, v) ∈ G.edgeSet` is strictly heavier than every edge along some `G`-walk `q` from
    `u` to `v` avoiding `e`, then NO minimum spanning tree of `G` contains `e`. -/
theorem kruskal_mst_cycle_property {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {u v : V} (_huv : G.Adj u v) (q : G.Walk u v)
    (havoid : s(u, v) ∉ q.edges)
    (hheavy : ∀ e ∈ q.edges, w e < w s(u, v))
    (T : SimpleGraph V) (hMST : IsMST G w T) :
    ¬ T.Adj u v := by
  intro hTuv
  let Tdel : SimpleGraph V := T.deleteEdges {s(u, v)}
  have huR : Tdel.Reachable u u := SimpleGraph.Reachable.refl u
  have hvR : ¬ Tdel.Reachable u v := delete_tree_edge_not_reachable hMST.2.1 hTuv
  obtain ⟨a, b, hmem_q, hGab, haR, hbR⟩ := walk_crosses_partition (Tdel.Reachable u) q huR hvR
  have hb_v : Tdel.Reachable v b := by
    rcases delete_tree_edge_two_components hMST.2.1 (x := u) (y := v) b with h1 | h2
    · exact (hbR h1).elim
    · exact h2
  have hne : s(a, b) ≠ s(u, v) := fun h => havoid (h ▸ hmem_q)
  have hnot_T : ¬ T.Adj a b := by
    intro hTab
    have hdel_ab : Tdel.Adj a b := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨hTab, by simpa using hne⟩
    exact hbR (haR.trans hdel_ab.reachable)
  obtain ⟨hT'_tree, _, hwt⟩ :=
    tree_edge_exchange w T hMST.2.1 hTuv (G.ne_of_adj hGab) hnot_T (Or.inl ⟨haR, hb_v⟩)
  have hT'_le : T.deleteEdges {s(u, v)} ⊔ SimpleGraph.fromEdgeSet {s(a, b)} ≤ G := by
    refine sup_le (le_trans (SimpleGraph.deleteEdges_le _) hMST.1) ?_
    intro p r hpr
    rw [SimpleGraph.fromEdgeSet_adj] at hpr
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hpr.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hGab
    · exact hGab.symm
  have hlt : w s(a, b) < w s(u, v) := hheavy s(a, b) hmem_q
  have hopt := hMST.2.2 _ hT'_le hT'_tree
  linarith

/-- **Unique Minimum Spanning Tree Theorem** (proved 100% from scratch):
    If the edge weight function `w` is injective on `G.edgeSet`, then any two minimum spanning
    trees `T₁, T₂` of `G` are identical (`T₁ = T₂`). -/
theorem kruskal_unique_mst_of_distinct_weights {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hinj : Set.InjOn w G.edgeSet)
    (T₁ T₂ : SimpleGraph V) (h₁ : IsMST G w T₁) (h₂ : IsMST G w T₂) :
    T₁ = T₂ := by
  by_contra hne
  let diff : Finset (Sym2 V) := (T₁.edgeFinset \ T₂.edgeFinset) ∪ (T₂.edgeFinset \ T₁.edgeFinset)
  have hdiff_ne : diff.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    ext a b
    have h1 : s(a, b) ∉ T₁.edgeFinset \ T₂.edgeFinset := fun h => by
      have : s(a, b) ∈ diff := Finset.mem_union_left _ h
      rw [hempty] at this; exact Finset.notMem_empty _ this
    have h2 : s(a, b) ∉ T₂.edgeFinset \ T₁.edgeFinset := fun h => by
      have : s(a, b) ∈ diff := Finset.mem_union_right _ h
      rw [hempty] at this; exact Finset.notMem_empty _ this
    simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, not_and,
      not_not] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨e, he_diff, he_min⟩ := Finset.exists_min_image diff w hdiff_ne
  -- Helper: if e ∈ Ta \ Tb with Ta, Tb both MSTs and e minimum in diff, derive contradiction!
  have hcontra : ∀ (Ta Tb : SimpleGraph V), IsMST G w Ta → IsMST G w Tb →
      e ∈ Ta.edgeFinset \ Tb.edgeFinset →
      (∀ e' ∈ Tb.edgeFinset \ Ta.edgeFinset, w e ≤ w e') → False := by
    intro Ta Tb hTa hTb he_ab hmin_ba
    have he_Ta : e ∈ Ta.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he_ab).1
    have he_not_Tb : e ∉ Tb.edgeSet := fun h => (Finset.mem_sdiff.mp he_ab).2 (SimpleGraph.mem_edgeFinset.mpr h)
    induction e using Sym2.ind with
    | _ u v =>
      have hTauv : Ta.Adj u v := he_Ta
      have hGuv : G.Adj u v := hTa.1 hTauv
      have hnot_Tb : ¬ Tb.Adj u v := he_not_Tb
      obtain ⟨q⟩ := hTb.2.1.1 u v
      let p := q.toPath
      -- Not all edges of p can lie in Ta (otherwise Ta would contain a cycle!)
      have hex_out : ∃ e' ∈ p.1.edges, e' ∉ Ta.edgeSet := by
        by_contra hall
        push Not at hall
        have hlift : ∀ {a b : V} (r : Tb.Walk a b), (∀ e' ∈ r.edges, e' ∈ Ta.edgeSet) →
            ∃ rA : Ta.Walk a b, rA.edges = r.edges ∧ rA.support = r.support := by
          intro a b r
          induction r with
          | nil => intro _; exact ⟨.nil, rfl, rfl⟩
          | @cons x y z hxy rest ih =>
            intro hmem
            have hTa_xy : Ta.Adj x y := hmem s(x, y) (by simp)
            obtain ⟨rA, hre, hrs⟩ := ih fun e' he' => hmem e' (by simp [he'])
            exact ⟨.cons hTa_xy rA, by simp [hre], by simp [hrs]⟩
        obtain ⟨rA, hre, hrs⟩ := hlift p.1 hall
        have hrA_path : rA.IsPath := by rw [SimpleGraph.Walk.isPath_def, hrs]; exact p.2.support_nodup
        have hnot_in_rA : s(v, u) ∉ rA.edges := by
          rw [hre, Sym2.eq_swap]
          intro hmem
          exact he_not_Tb (SimpleGraph.Walk.edges_subset_edgeSet p.1 hmem)
        have hcyc : (SimpleGraph.Walk.cons hTauv.symm rA).IsCycle :=
          ⟨⟨⟨List.nodup_cons.mpr ⟨hnot_in_rA, hrA_path.edges_nodup⟩⟩,
            fun h => by cases h⟩, hrA_path.support_nodup⟩
        exact hTa.2.1.isAcyclic _ hcyc
      obtain ⟨e', he'_p, he'_not_Ta⟩ := hex_out
      have he'_Tb : e' ∈ Tb.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet p.1 he'_p
      induction e' using Sym2.ind with
      | _ x y =>
        have hTbxy : Tb.Adj x y := he'_Tb
        have hsep := path_splits_at_edge p.1 p.2 he'_p
        obtain ⟨hT'_tree, _, hwt⟩ :=
          tree_edge_exchange w Tb hTb.2.1 hTbxy (G.ne_of_adj hGuv) hnot_Tb hsep
        have hT'_le : Tb.deleteEdges {s(x, y)} ⊔ SimpleGraph.fromEdgeSet {s(u, v)} ≤ G := by
          refine sup_le (le_trans (SimpleGraph.deleteEdges_le _) hTb.1) ?_
          intro a b hab
          rw [SimpleGraph.fromEdgeSet_adj] at hab
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hab.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hGuv
          · exact hGuv.symm
        have he'_mem_ba : s(x, y) ∈ Tb.edgeFinset \ Ta.edgeFinset :=
          Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hTbxy, fun h => he'_not_Ta (SimpleGraph.mem_edgeFinset.mp h)⟩
        have hle_w : w s(u, v) ≤ w s(x, y) := hmin_ba s(x, y) he'_mem_ba
        have hne_edges : s(u, v) ≠ s(x, y) := fun h => he'_not_Ta (h ▸ hTauv)
        have hne_w : w s(u, v) ≠ w s(x, y) := fun h =>
          hne_edges (hinj (hTa.1 hTauv) (hTb.1 hTbxy) h)
        have hlt_w : w s(u, v) < w s(x, y) := lt_of_le_of_ne hle_w hne_w
        have hopt := hTb.2.2 _ hT'_le hT'_tree
        linarith
  rcases Finset.mem_union.mp he_diff with h12 | h21
  · exact hcontra T₁ T₂ h₁ h₂ h12 fun e' he' => he_min e' (Finset.mem_union_right _ he')
  · exact hcontra T₂ T₁ h₂ h₁ h21 fun e' he' => he_min e' (Finset.mem_union_left _ he')

end
end KruskalMST
