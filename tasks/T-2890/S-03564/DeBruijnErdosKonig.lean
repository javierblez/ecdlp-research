import Mathlib

/-!
# De Bruijn-Erdos Infinite Graph Coloring Compactness Theorem (1951) & Konig's Infinity Lemma (1927)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `debruijn_erdos_graph_coloring`: **De Bruijn-Erdos Compactness Theorem (1951)** —
   for ANY (possibly uncountable!) graph `G : SimpleGraph V` and any `k : ℕ`, if every finite
   vertex subset `S : Finset V` admits a proper `k`-coloring (`∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v`),
   then the ENTIRE infinite graph `G` admits a global proper `k`-coloring `c : V → Fin k`
   (proved 100% from scratch via Tychonoff compactness of `V → Fin k` with the discrete topology on `Fin k`!).
2. `konig_infinity_lemma`: **Konig's Infinity Lemma (1927)** —
   if a rooted directed relation `children : V → Finset V` has finite branching at every node and
   reaches vertices at every finite depth `d : ℕ` from root `r` (equivalently: infinitely many
   nodes reachable from `r` in a finite-branching tree/DAG), then there exists an infinite ray
   `ray : ℕ → V` starting at `ray 0 = r` with `∀ n, ray (n + 1) ∈ children (ray n)`.
-/

namespace DeBruijnErdosKonig

open Finset Topology Filter SimpleGraph

/-- **De Bruijn-Erdos Infinite Graph Coloring Compactness Theorem (1951)** (proved 100% from scratch):
    For any simple graph `G` on an arbitrary (possibly infinite) vertex type `V` and any `k : ℕ`:
    if every finite vertex subset `S : Finset V` admits a proper `k`-coloring, then `G` admits a
    global proper `k`-coloring `c : V → Fin k`. -/
theorem debruijn_erdos_graph_coloring {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (hfin : ∀ S : Finset V, ∃ c : V → Fin k, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v) :
    ∃ c : V → Fin k, ∀ u v : V, G.Adj u v → c u ≠ c v := by
  -- Equip Fin k with the discrete topology; by Tychonoff's theorem, V → Fin k is compact!
  let _ : TopologicalSpace (Fin k) := ⊥
  have _ : DiscreteTopology (Fin k) := ⟨rfl⟩
  have _ : CompactSpace (V → Fin k) := Pi.compactSpace
  -- Index closed constraints by pairs (u, v) with G.Adj u v
  let E : Type _ := { p : V × V // G.Adj p.1 p.2 }
  let C : E → Set (V → Fin k) := fun e => { c : V → Fin k | c e.1.1 ≠ c e.1.2 }
  have hclosed : ∀ e : E, IsClosed (C e) := by
    intro e
    have hcont : Continuous (fun c : V → Fin k => (c e.1.1, c e.1.2)) :=
      (continuous_apply e.1.1).prodMk (continuous_apply e.1.2)
    have hcl_diag : IsClosed { q : Fin k × Fin k | q.1 ≠ q.2 } := isClosed_discrete _
    exact hcl_diag.preimage hcont
  have hfip : ∀ t : Finset E, (⋂ e ∈ t, C e).Nonempty := by
    intro t
    classical
    let S : Finset V := t.biUnion fun e => {e.1.1, e.1.2}
    obtain ⟨c, hc⟩ := hfin S
    refine ⟨c, ?_⟩
    rw [Set.mem_iInter₂]
    intro e he
    have h1 : e.1.1 ∈ S := Finset.mem_biUnion.mpr ⟨e, he, by simp⟩
    have h2 : e.1.2 ∈ S := Finset.mem_biUnion.mpr ⟨e, he, by simp⟩
    exact hc e.1.1 h1 e.1.2 h2 e.2
  -- Finite intersection property in a compact space gives nonempty total intersection!
  have hnonempty : (⋂ e : E, C e).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨t, ht⟩ := IsCompact.elim_finite_subfamily_closed (isCompact_univ (X := V → Fin k)) C hclosed
      (by rw [hempty]; exact Set.disjoint_right.mpr fun _ h => h.elim)
    obtain ⟨c, hc⟩ := hfip t
    exact Set.disjoint_left.mp ht (Set.mem_univ c) hc
  obtain ⟨c, hc⟩ := hnonempty
  refine ⟨c, fun u v huv => ?_⟩
  have hmem := Set.mem_iInter.mp hc ⟨(u, v), huv⟩
  exact hmem

/-- Reachability by an exact `d`-step directed path in a finite-branching graph `children`. -/
def HasDepthPath {V : Type*} (children : V → Finset V) : ℕ → V → Prop
  | 0, _ => True
  | d + 1, v => ∃ w ∈ children v, HasDepthPath children d w

/-- A node has arbitrarily long directed paths starting from it. -/
def HasArbitraryDepth {V : Type*} (children : V → Finset V) (v : V) : Prop :=
  ∀ d : ℕ, HasDepthPath children d v

private lemma hasDepthPath_mono {V : Type*} (children : V → Finset V) :
    ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → ∀ v : V, HasDepthPath children d₂ v → HasDepthPath children d₁ v := by
  intro d₁
  induction d₁ with
  | zero => intro _ _ _ _; trivial
  | succ d₁ ih =>
    intro d₂ hle v hpath
    cases d₂ with
    | zero => omega
    | succ d₂ =>
      obtain ⟨w, hw, hrest⟩ := hpath
      exact ⟨w, hw, ih (by omega) w hrest⟩

/-- **Konig's Infinity Lemma (1927)** (proved 100% from scratch):
    If every node `v` has finitely many children `children v : Finset V` and the root `r` admits
    directed paths of every finite length `d : ℕ`, then there exists an infinite ray `ray : ℕ → V`
    with `ray 0 = r` and `∀ n, ray (n + 1) ∈ children (ray n)`. -/
theorem konig_infinity_lemma {V : Type*} (children : V → Finset V) (r : V)
    (hinf : HasArbitraryDepth children r) :
    ∃ ray : ℕ → V, ray 0 = r ∧ ∀ n : ℕ, ray (n + 1) ∈ children (ray n) := by
  classical
  -- Key Pigeonhole step: any node with arbitrary depth has a child with arbitrary depth!
  have hstep : ∀ v : V, HasArbitraryDepth children v →
      ∃ w ∈ children v, HasArbitraryDepth children w := by
    intro v hv
    by_contra hnone
    push Not at hnone
    -- Every child w ∈ children v has a failing depth d_w
    have hfail : ∀ w ∈ children v, ∃ d : ℕ, ¬ HasDepthPath children d w := by
      intro w hw
      have hnot := hnone w hw
      unfold HasArbitraryDepth at hnot
      push Not at hnot
      exact hnot
    choose dfail hdfail using fun (w : {x // x ∈ children v}) => hfail w.1 w.2
    let D : ℕ := (children v).attach.sup fun w => dfail w
    obtain ⟨w, hw, hpath⟩ := hv (D + 1)
    have hle : dfail ⟨w, hw⟩ ≤ D :=
      Finset.le_sup (f := fun u : {x // x ∈ children v} => dfail u) (Finset.mem_attach _ ⟨w, hw⟩)
    exact hdfail ⟨w, hw⟩ (hasDepthPath_mono children hle w hpath)
  -- Recursively construct the infinite ray staying inside {v | HasArbitraryDepth children v}!
  let next : {v : V // HasArbitraryDepth children v} → {v : V // HasArbitraryDepth children v} :=
    fun v =>
      let h := hstep v.1 v.2
      ⟨Classical.choose h, (Classical.choose_spec h).2⟩
  let seq : ℕ → {v : V // HasArbitraryDepth children v} := fun n => Nat.rec ⟨r, hinf⟩ (fun _ acc => next acc) n
  refine ⟨fun n => (seq n).1, rfl, fun n => ?_⟩
  change (next (seq n)).1 ∈ children (seq n).1
  exact (Classical.choose_spec (hstep (seq n).1 (seq n).2)).1

end DeBruijnErdosKonig
