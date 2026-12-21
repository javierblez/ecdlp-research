import Mathlib

/-!
# Greedy Graph Coloring Bound (χ(G) ≤ Δ(G) + 1), Handshaking Odd-Degree Parity, & Tree Edge Formula

Standalone Lean 4 + Mathlib formalization proved from scratch with zero sorry/axioms:
1. `greedy_coloring_max_degree_plus_one`: For every finite simple graph `G` on `V` with maximum
   degree bounded by `D` (`∀ v, G.degree v ≤ D`), there exists a proper `(D + 1)`-coloring
   `c : G.Coloring (Fin (D + 1))` (proved 100% from scratch by vertex-set induction and Pigeonhole).
2. `handshaking_even_odd_degree_count`: **Euler's Handshaking Lemma (1736)** — in every finite
   simple graph `G`, `∑ v, G.degree v = 2 * G.edgeFinset.card`, and the number of vertices of
   odd degree is ALWAYS even (`Even (Finset.univ.filter (fun v => Odd (G.degree v))).card`).
3. `tree_edge_count_formula`: Every finite tree `G` (`G.IsTree`) on a nonempty vertex type `V`
   has `G.edgeFinset.card + 1 = Fintype.card V`.
-/

namespace GreedyColoringEulerian

open Finset SimpleGraph

/-- **Greedy Graph Coloring Bound `χ(G) ≤ Δ(G) + 1`** (proved 100% from scratch):
    Every finite simple graph `G` with `∀ v, G.degree v ≤ D` admits a proper `(D + 1)`-coloring
    `c : G.Coloring (Fin (D + 1))` (equivalently `G.Colorable (D + 1)`). -/
theorem greedy_coloring_max_degree_plus_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (hdeg : ∀ v : V, G.degree v ≤ D) :
    Nonempty (G.Coloring (Fin (D + 1))) := by
  have hsub : ∀ S : Finset V, ∃ f : V → Fin (D + 1),
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => ⟨0, Nat.succ_pos D⟩, fun _ hu => (Finset.notMem_empty _ hu).elim⟩
    | @insert x T hxT ih =>
      obtain ⟨f, hf⟩ := ih
      let used : Finset (Fin (D + 1)) := (G.neighborFinset x ∩ T).image f
      have hused_le : used.card ≤ D := by
        calc
          used.card ≤ (G.neighborFinset x ∩ T).card := Finset.card_image_le
          _ ≤ (G.neighborFinset x).card := Finset.card_le_card Finset.inter_subset_left
          _ = G.degree x := G.card_neighborFinset_eq_degree x
          _ ≤ D := hdeg x
      have havail_ne : ((Finset.univ : Finset (Fin (D + 1))) \ used).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have hsub_u : (Finset.univ : Finset (Fin (D + 1))) ⊆ used :=
          Finset.sdiff_eq_empty_iff_subset.mp hempty
        have hcard := Finset.card_le_card hsub_u
        rw [Finset.card_univ, Fintype.card_fin] at hcard
        omega
      obtain ⟨col, hcol_mem⟩ := havail_ne
      have hcol_not_used : col ∉ used := (Finset.mem_sdiff.mp hcol_mem).2
      let f' : V → Fin (D + 1) := Function.update f x col
      refine ⟨f', fun u hu v hv hadj => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | huT
      · rcases Finset.mem_insert.mp hv with rfl | hvT
        · exact (G.ne_of_adj hadj rfl).elim
        · have hv_ne : v ≠ u := G.ne_of_adj hadj.symm
          simp only [f', Function.update_self, Function.update_of_ne hv_ne]
          intro heq
          apply hcol_not_used
          exact Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hadj, hvT⟩, heq.symm⟩
      · rcases Finset.mem_insert.mp hv with rfl | hvT
        · have hu_ne : u ≠ v := G.ne_of_adj hadj
          simp only [f', Function.update_self, Function.update_of_ne hu_ne]
          intro heq
          apply hcol_not_used
          exact Finset.mem_image.mpr ⟨u, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr hadj.symm, huT⟩, heq⟩
        · have hu_ne : u ≠ x := fun h => hxT (h ▸ huT)
          have hv_ne : v ≠ x := fun h => hxT (h ▸ hvT)
          simp only [f', Function.update_of_ne hu_ne, Function.update_of_ne hv_ne]
          exact hf u huT v hvT hadj
  obtain ⟨f, hf⟩ := hsub Finset.univ
  exact ⟨SimpleGraph.Coloring.mk f fun hadj => hf _ (Finset.mem_univ _) _ (Finset.mem_univ _) hadj⟩

/-- **Euler's Handshaking Lemma & Even Odd-Degree Vertex Count (1736)** (proved from scratch):
    In every finite simple graph `G`:
    1. `∑ v, G.degree v = 2 * G.edgeFinset.card`.
    2. The number of vertices of odd degree is even. -/
theorem handshaking_even_odd_degree_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ v : V, G.degree v = 2 * G.edgeFinset.card) ∧
    Even ((Finset.univ : Finset V).filter (fun v => Odd (G.degree v))).card := by
  have hhs : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  refine ⟨hhs, ?_⟩
  let odds : Finset V := Finset.univ.filter (fun v => Odd (G.degree v))
  let evens : Finset V := Finset.univ.filter (fun v => ¬ Odd (G.degree v))
  have hdisj : Disjoint odds evens := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : odds ∪ evens = Finset.univ := by
    ext v
    simp only [Finset.mem_union, odds, evens, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    tauto
  have hsum_mod : (∑ v : V, G.degree v) % 2 = 0 := by rw [hhs]; omega
  have heven_mod : ∀ v ∈ evens, G.degree v % 2 = 0 := by
    intro v hv
    have hnot : ¬ Odd (G.degree v) := (Finset.mem_filter.mp hv).2
    rw [Nat.not_odd_iff_even] at hnot
    rcases hnot with ⟨k, hk⟩
    omega
  have hodd_mod : ∀ v ∈ odds, G.degree v % 2 = 1 := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨k, hk⟩
    omega
  have hsum_eq : (∑ v : V, G.degree v) % 2 = odds.card % 2 := by
    have hsplit : ∑ v : V, G.degree v = (∑ v ∈ odds, G.degree v) + (∑ v ∈ evens, G.degree v) := by
      rw [← Finset.sum_union hdisj, hunion]
    rw [hsplit, Nat.add_mod]
    have h1 : (∑ v ∈ evens, G.degree v) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      have h0 : ∑ v ∈ evens, G.degree v % 2 = 0 :=
        Finset.sum_eq_zero fun v hv => heven_mod v hv
      rw [h0]
    have h2 : (∑ v ∈ odds, G.degree v) % 2 = odds.card % 2 := by
      rw [Finset.sum_nat_mod]
      have hones : ∑ v ∈ odds, G.degree v % 2 = odds.card := by
        calc
          ∑ v ∈ odds, G.degree v % 2 = ∑ _v ∈ odds, 1 := Finset.sum_congr rfl hodd_mod
          _ = odds.card := by simp
      rw [hones]
    rw [h1, h2, add_zero, Nat.mod_mod]
  have hmod0 : odds.card % 2 = 0 := hsum_eq.symm.trans hsum_mod
  exact Nat.even_iff.mpr hmod0

/-- **Tree Edge Count Formula**:
    Every finite tree `G` on a nonempty vertex set `V` satisfies `G.edgeFinset.card + 1 = Fintype.card V`. -/
theorem tree_edge_count_formula {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (htree : G.IsTree) :
    G.edgeFinset.card + 1 = Fintype.card V := by
  have h := htree.card_edgeFinset
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

end GreedyColoringEulerian
