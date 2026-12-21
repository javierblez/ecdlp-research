import Mathlib

/-!
# Brooks' Graph Coloring Theorem (1941): `χ(G) ≤ Δ(G)` for Connected Non-Complete Graphs (`Δ ≥ 3`)

We formalize **R. L. Brooks' Theorem (1941)** 100% from scratch in standalone Lean 4 + Mathlib
following Lovász's (1975) structural proof together with a direct minimal-component two-end-blocks
argument (requiring zero external block-cut-tree library):

## Main Formalized Theorems (Zero `sorry`, Standard Axioms Only)
1. `greedy_color_all` (`χ(G) ≤ Δ(G) + 1` for EVERY finite simple graph).
2. `greedy_color_to_root`: Unified strong-induction coloring lemma — given a properly `Δ`-colored
   seed `seed` and a connected remainder `R` disjoint from `seed` containing a root `w ∈ R` such that
   every `z ∈ R \ {w}` has `deg G z ≤ Δ` and either `deg G w < Δ` or `w` has two distinct identically
   colored neighbors in `seed`, the coloring extends to a proper `Δ`-coloring of `seed ∪ R`.
   (Uses maximum-BFS-distance leaf removal so `R.erase z` remains connected at every step!)
3. `brooks_of_not_regular`: Every connected graph with max degree `≤ Δ` (`Δ ≥ 1`) having at least
   one vertex of degree `< Δ` is `Δ`-colorable.
4. `brooks_of_cut_vertex`: Every connected graph with max degree `≤ Δ` (`Δ ≥ 1`) that possesses a
   cut-vertex is `Δ`-colorable (splitting into components around the cut-vertex, coloring each
   component via `brooks_of_not_regular`, and permuting colors to agree at the cut-vertex).
5. `exists_cherry_of_two_connected`: In every 2-connected `Δ`-regular non-complete graph (`Δ ≥ 3`),
   there exists a cherry `(u, v, w)` with `G.Adj w u`, `G.Adj w v`, `¬ G.Adj u v`, `u ≠ v`,
   and `G \ {u, v}` connected! (Proved cleanly by splitting on whether `G - x` is 2-connected or
   extracting two disjoint minimal separating components `C₁, C₂` of `G - x`.)
6. `brooks_theorem`: **Brooks' Theorem (1941)** — every connected finite simple graph `G` with
   maximum degree `≤ Δ` (`Δ ≥ 3`) that is NOT complete (`∃ a b, a ≠ b ∧ ¬ G.Adj a b`) admits a
   proper vertex coloring `col : V → Fin Δ`!
-/

namespace BrooksTheorem

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex degree of `v` in a finite simple graph `G`. -/
def deg (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (Finset.univ.filter fun w : V => G.Adj v w).card

/-- Proper vertex coloring of `G` restricted to a subset `S : Finset V` using `k` colors. -/
def IsProperOn (G : SimpleGraph V) (S : Finset V) (k : ℕ) (col : V → Fin k) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → col u ≠ col v

/-- Global proper `k`-vertex-coloring of `G`. -/
def IsProper (G : SimpleGraph V) (k : ℕ) (col : V → Fin k) : Prop :=
  ∀ u v : V, G.Adj u v → col u ≠ col v

/-- Reachability inside an induced vertex subset `S : Finset V`. -/
def ReachOn (G : SimpleGraph V) (S : Finset V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ G.Adj a b) u v

/-- Induced subgraph `G[S]` is connected. -/
def IsConnectedOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ReachOn G S u v

/-- Bounded-length walk predicate inside `S : Finset V` (used for BFS distance & leaf removal). -/
inductive WalkLenOn (G : SimpleGraph V) (S : Finset V) : ℕ → V → V → Prop
  | zero {u : V} (hu : u ∈ S) : WalkLenOn G S 0 u u
  | succ {k : ℕ} {u v w : V} (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v)
      (hrest : WalkLenOn G S k v w) : WalkLenOn G S (k + 1) u w

/-! ### Part 1: Basic Connectivity & BFS Leaf-Removal Lemma -/

omit [Fintype V] [DecidableEq V] in
private lemma reachOn_symm {G : SimpleGraph V} {S : Finset V} {u v : V}
    (h : ReachOn G S u v) : ReachOn G S v u :=
  h.head_induction_on .refl fun hab _ ih => ih.tail ⟨hab.2.1, hab.1, G.symm.symm _ _ hab.2.2⟩

omit [Fintype V] [DecidableEq V] in
private lemma reachOn_mono {G : SimpleGraph V} {S T : Finset V} (hST : S ⊆ T) {u v : V}
    (h : ReachOn G S u v) : ReachOn G T u v :=
  h.head_induction_on .refl fun hab _ ih =>
    Relation.ReflTransGen.head ⟨hST hab.1, hST hab.2.1, hab.2.2⟩ ih

omit [Fintype V] [DecidableEq V] in
private lemma walkLenOn_to_reachOn {G : SimpleGraph V} {S : Finset V} {k : ℕ} {u v : V}
    (h : WalkLenOn G S k u v) : ReachOn G S u v := by
  induction h with
  | zero _ => exact .refl
  | succ hu hv huv _ ih => exact Relation.ReflTransGen.head ⟨hu, hv, huv⟩ ih

omit [Fintype V] [DecidableEq V] in
private lemma reachOn_to_walkLenOn {G : SimpleGraph V} {S : Finset V} {u v : V}
    (hu : u ∈ S) (h : ReachOn G S u v) : ∃ k : ℕ, WalkLenOn G S k u v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .zero hu⟩
  | @head a b hab _ ih =>
    obtain ⟨k, hk⟩ := ih hab.2.1
    exact ⟨k + 1, .succ hab.1 hab.2.1 hab.2.2 hk⟩

omit [Fintype V] in
/-- If `R` is connected and contains `w`, with `2 ≤ R.card`, there exists a vertex `z ∈ R` (`z ≠ w`)
    such that `R.erase z` is STILL connected AND `z` has a neighbor in `R.erase z`! -/
private lemma exists_noncut_leaf {G : SimpleGraph V} {R : Finset V} {w : V}
    (hconn : IsConnectedOn G R) (hw : w ∈ R) (hcard : 2 ≤ R.card) :
    ∃ z ∈ R, z ≠ w ∧ IsConnectedOn G (R.erase z) ∧ ∃ p ∈ R.erase z, G.Adj z p := by
  classical
  -- Define shortest-path distance dist(u) = Nat.find (∃ k, WalkLenOn G R k u w) for u ∈ R!
  have hex : ∀ u ∈ R, ∃ k : ℕ, WalkLenOn G R k u w := fun u hu =>
    reachOn_to_walkLenOn hu (hconn u hu w hw)
  let dist : V → ℕ := fun u => if hu : u ∈ R then Nat.find (hex u hu) else 0
  have hdist_spec : ∀ u (hu : u ∈ R), WalkLenOn G R (dist u) u w := by
    intro u hu
    dsimp only [dist]
    simp only [hu, ↓reduceDIte]
    exact Nat.find_spec (hex u hu)
  have hdist_min : ∀ u (hu : u ∈ R) (k : ℕ), WalkLenOn G R k u w → dist u ≤ k := by
    intro u hu k hk
    dsimp only [dist]
    simp only [hu, ↓reduceDIte]
    exact Nat.find_min' (hex u hu) hk
  have hR_ne : R.Nonempty := ⟨w, hw⟩
  obtain ⟨z, hzR, hz_max⟩ := Finset.exists_max_image R dist hR_ne
  -- Note dist w = 0, and any u ≠ w has dist u ≥ 1, so z ≠ w!
  have hdist_w : dist w = 0 := Nat.eq_zero_of_le_zero (hdist_min w hw 0 (.zero hw))
  have hother : ∃ u ∈ R, u ≠ w := by
    by_contra hno
    push Not at hno
    have hsub : R ⊆ {w} := fun u hu => Finset.mem_singleton.mpr (hno u hu)
    have hc := Finset.card_le_card hsub
    simp at hc
    omega
  obtain ⟨u₀, hu₀R, hu₀w⟩ := hother
  have hdist_u₀ : 1 ≤ dist u₀ := by
    by_contra h0
    have hd0 : dist u₀ = 0 := by omega
    have hw0 := hdist_spec u₀ hu₀R
    rw [hd0] at hw0
    cases hw0
    exact hu₀w rfl
  have hdist_z : 1 ≤ dist z := le_trans hdist_u₀ (hz_max u₀ hu₀R)
  have hzw : z ≠ w := fun heq => by subst heq; omega
  -- Every walk of minimal length from any y ∈ R.erase z to w avoids z!
  have havoid : ∀ (k : ℕ) (y : V) (hy : y ∈ R), y ≠ z → WalkLenOn G R k y w →
      k ≤ dist z → ReachOn G (R.erase z) y w := by
    intro k
    induction k with
    | zero =>
      intro y _ _ hwalk _
      cases hwalk
      exact .refl
    | succ k ih =>
      intro y hy hyz hwalk hk_le
      cases hwalk with
      | @succ _ _ v _ _ hv huv hrest =>
        have hv_ne_z : v ≠ z := by
          intro hvz
          subst hvz
          have hdz_le : dist v ≤ k := hdist_min v hv k hrest
          omega
        have hstep := ih v hv hv_ne_z hrest (by omega)
        exact Relation.ReflTransGen.head
          ⟨Finset.mem_erase.mpr ⟨hyz, hy⟩, Finset.mem_erase.mpr ⟨hv_ne_z, hv⟩, huv⟩ hstep
  have hconn' : IsConnectedOn G (R.erase z) := by
    intro a ha b hb
    have haR : a ∈ R := (Finset.mem_erase.mp ha).2
    have haz : a ≠ z := (Finset.mem_erase.mp ha).1
    have hbR : b ∈ R := (Finset.mem_erase.mp hb).2
    have hbz : b ≠ z := (Finset.mem_erase.mp hb).1
    have haw := havoid (dist a) a haR haz (hdist_spec a haR) (hz_max a haR)
    have hbw := havoid (dist b) b hbR hbz (hdist_spec b hbR) (hz_max b hbR)
    exact haw.trans (reachOn_symm hbw)
  -- Extract a neighbor p ∈ R.erase z of z from the first step of z's shortest walk to w!
  have hnbr : ∃ p ∈ R.erase z, G.Adj z p := by
    have hwz := hdist_spec z hzR
    cases hdz_eq : dist z with
    | zero => omega
    | succ k' =>
      rw [hdz_eq] at hwz
      cases hwz with
      | @succ _ _ p _ _ hp hzp _ =>
        exact ⟨p, Finset.mem_erase.mpr ⟨(G.ne_of_adj hzp).symm, hp⟩, hzp⟩
  exact ⟨z, hzR, hzw, hconn', hnbr⟩

/-! ### Part 2: Unified Greedy Coloring Lemma (`greedy_color_to_root`) -/

/-- **Greedy `(Δ + 1)`-Coloring Bound** (`χ(G) ≤ Δ(G) + 1`):
    Every finite simple graph of maximum degree `≤ Δ` admits a proper `(Δ + 1)`-coloring. -/
theorem greedy_color_all {Δ : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, deg G v ≤ Δ) :
    ∃ col : V → Fin (Δ + 1), IsProper G (Δ + 1) col := by
  suffices h : ∀ S : Finset V, ∃ col : V → Fin (Δ + 1), IsProperOn G S (Δ + 1) col by
    obtain ⟨col, hcol⟩ := h Finset.univ
    exact ⟨col, fun u v huv => hcol u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, Nat.succ_pos Δ⟩, fun _ hu => by simp at hu⟩
  | @insert x S' hx ih =>
    obtain ⟨col, hcol⟩ := ih
    let nbrs := S'.filter fun y => G.Adj x y
    let used := nbrs.image col
    have hcard : used.card < (Finset.univ : Finset (Fin (Δ + 1))).card := by
      calc used.card ≤ nbrs.card := Finset.card_image_le
        _ ≤ deg G x := Finset.card_le_card fun y hy => by
            simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact hy.2
        _ ≤ Δ := hdeg x
        _ < Δ + 1 := Nat.lt_succ_self Δ
        _ = (Finset.univ : Finset (Fin (Δ + 1))).card := by simp
    obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨Function.update col x c, fun u hu v hv huv => ?_⟩
    rcases Finset.mem_insert.mp hu with hux | hu' <;>
    rcases Finset.mem_insert.mp hv with hvx | hv'
    · subst u; subst v; exact (G.loopless.irrefl _ huv).elim
    · subst u
      have hv_ne : v ≠ x := (G.ne_of_adj huv).symm
      simp only [Function.update_self, Function.update_of_ne hv_ne]
      intro heq
      exact hc_not (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv', huv⟩, heq.symm⟩)
    · subst v
      have hu_ne : u ≠ x := G.ne_of_adj huv
      simp only [Function.update_self, Function.update_of_ne hu_ne]
      intro heq
      exact hc_not (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu', G.symm.symm _ _ huv⟩, heq⟩)
    · have hux : u ≠ x := fun h => hx (h ▸ hu')
      have hvx : v ≠ x := fun h => hx (h ▸ hv')
      simp only [Function.update_of_ne hux, Function.update_of_ne hvx]
      exact hcol u hu' v hv' huv

/-- **Unified Rooted Greedy `Δ`-Coloring Lemma**:
    Suppose `seed` is properly `Δ`-colored by `col₀`, `R` is connected and disjoint from `seed`
    with root `w ∈ R`, every `z ∈ R \ {w}` has `deg G z ≤ Δ`, and at `w` EITHER:
    - `deg G w < Δ`, OR
    - `deg G w ≤ Δ` and `w` has two distinct neighbors `u₁, u₂ ∈ seed` with `col₀ u₁ = col₀ u₂`.
    Then `col₀` extends to a proper `Δ`-coloring on `seed ∪ R`! -/
theorem greedy_color_to_root {Δ : ℕ} (hΔ : 1 ≤ Δ) (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V} :
    ∀ (n : ℕ) (seed R : Finset V) (col₀ : V → Fin Δ),
      R.card = n →
      Disjoint seed R →
      w ∈ R →
      IsConnectedOn G R →
      IsProperOn G seed Δ col₀ →
      (∀ z ∈ R, z ≠ w → deg G z ≤ Δ) →
      (deg G w < Δ ∨ (deg G w ≤ Δ ∧ ∃ u₁ ∈ seed, ∃ u₂ ∈ seed, u₁ ≠ u₂ ∧
        G.Adj w u₁ ∧ G.Adj w u₂ ∧ col₀ u₁ = col₀ u₂)) →
      ∃ col : V → Fin Δ, IsProperOn G (seed ∪ R) Δ col ∧ ∀ x ∈ seed, col x = col₀ x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro seed R col₀ hRcard hdisj hwR hconn hprop hdeg_rest hroot
    by_cases h1 : R.card ≤ 1
    · -- Base case: R = {w}! Color w with a color not used on its neighbors in seed!
      have hR_eq : R = {w} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hxR
          by_contra hxw
          have hsub : ({x, w} : Finset V) ⊆ R := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact hxR
            · rw [Finset.mem_singleton.mp hy']; exact hwR
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hxw] at hc
          omega
        · rintro rfl; exact hwR
      let nbrs := seed.filter fun y => G.Adj w y
      let used := nbrs.image col₀
      have hcard_lt : used.card < (Finset.univ : Finset (Fin Δ)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        rcases hroot with hw_lt | ⟨hw_le, u₁, hu₁, u₂, hu₂, hne12, hadj1, hadj2, hcol12⟩
        · calc used.card ≤ nbrs.card := Finset.card_image_le
            _ ≤ deg G w := Finset.card_le_card fun y hy => by
                simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy.2
            _ < Δ := hw_lt
        · have hu₁_in : u₁ ∈ nbrs := Finset.mem_filter.mpr ⟨hu₁, hadj1⟩
          have hu₂_in : u₂ ∈ nbrs := Finset.mem_filter.mpr ⟨hu₂, hadj2⟩
          have hu₂_er : u₂ ∈ nbrs.erase u₁ := Finset.mem_erase.mpr ⟨hne12.symm, hu₂_in⟩
          have him_eq : nbrs.image col₀ = (nbrs.erase u₁).image col₀ := by
            ext c
            simp only [Finset.mem_image, Finset.mem_erase]
            constructor
            · rintro ⟨y, hy, rfl⟩
              by_cases hy1 : y = u₁
              · exact ⟨u₂, ⟨hne12.symm, hu₂_in⟩, (hy1 ▸ hcol12).symm⟩
              · exact ⟨y, ⟨hy1, hy⟩, rfl⟩
            · rintro ⟨y, ⟨_, hy⟩, rfl⟩
              exact ⟨y, hy, rfl⟩
          have hlt_nbrs : used.card < nbrs.card := by
            dsimp only [used]
            rw [him_eq]
            have hle1 : ((nbrs.erase u₁).image col₀).card ≤ (nbrs.erase u₁).card := Finset.card_image_le
            rw [Finset.card_erase_of_mem hu₁_in] at hle1
            have hpos : 1 ≤ nbrs.card := Finset.card_pos.mpr ⟨u₁, hu₁_in⟩
            omega
          have hnbrs_le : nbrs.card ≤ deg G w := Finset.card_le_card fun y hy => by
            simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy.2
          omega
      obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      have hw_not_seed : w ∉ seed := Finset.disjoint_right.mp hdisj hwR
      refine ⟨Function.update col₀ w c, ?_, fun x hx => ?_⟩
      · intro u hu v hv huv
        rw [hR_eq] at hu hv
        rcases Finset.mem_union.mp hu with huS | huw <;>
        rcases Finset.mem_union.mp hv with hvS | hvw
        · have huw' : u ≠ w := fun h => hw_not_seed (h ▸ huS)
          have hvw' : v ≠ w := fun h => hw_not_seed (h ▸ hvS)
          simp only [Function.update_of_ne huw', Function.update_of_ne hvw']
          exact hprop u huS v hvS huv
        · rw [Finset.mem_singleton.mp hvw] at huv ⊢
          have huw' : u ≠ w := G.ne_of_adj huv
          simp only [Function.update_self, Function.update_of_ne huw']
          intro heq
          exact hc_not (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huS, G.symm.symm _ _ huv⟩, heq⟩)
        · rw [Finset.mem_singleton.mp huw] at huv ⊢
          have hvw' : v ≠ w := (G.ne_of_adj huv).symm
          simp only [Function.update_self, Function.update_of_ne hvw']
          intro heq
          exact hc_not (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, huv⟩, heq.symm⟩)
        · rw [Finset.mem_singleton.mp huw, Finset.mem_singleton.mp hvw] at huv
          exact (G.loopless.irrefl w huv).elim
      · have hxw : x ≠ w := fun h => hw_not_seed (h ▸ hx)
        exact Function.update_of_ne hxw c col₀
    · -- Inductive step: 2 ≤ R.card! Peel off a non-cut leaf z ∈ R \ {w} with neighbor p ∈ R.erase z!
      have h2 : 2 ≤ R.card := by omega
      obtain ⟨z, hzR, hzw, hconn', p, hpR', hzp⟩ := exists_noncut_leaf hconn hwR h2
      have hz_not_seed : z ∉ seed := Finset.disjoint_right.mp hdisj hzR
      have hp_not_seed : p ∉ seed := Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hpR').2
      let nbrs := seed.filter fun y => G.Adj z y
      let used := nbrs.image col₀
      have hnbrs_lt : nbrs.card < deg G z := by
        have hsub : insert p nbrs ⊆ Finset.univ.filter fun y => G.Adj z y := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hzp⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy').2⟩
        have hp_not_nbrs : p ∉ nbrs := fun h => hp_not_seed (Finset.mem_filter.mp h).1
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hp_not_nbrs] at hc
        exact hc
      have hcard_lt : used.card < (Finset.univ : Finset (Fin Δ)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        have h1' : used.card ≤ nbrs.card := Finset.card_image_le
        have h2' : deg G z ≤ Δ := hdeg_rest z hzR hzw
        omega
      obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      let seed' := insert z seed
      let R' := R.erase z
      let col₁ := Function.update col₀ z c
      have hdisj' : Disjoint seed' R' := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact (Finset.mem_erase.mp hx').1 rfl
        · exact Finset.disjoint_left.mp hdisj hxS (Finset.mem_erase.mp hx').2
      have hwR' : w ∈ R' := Finset.mem_erase.mpr ⟨hzw.symm, hwR⟩
      have hprop₁ : IsProperOn G seed' Δ col₁ := by
        intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with huz | huS <;>
        rcases Finset.mem_insert.mp hv with hvz | hvS
        · subst u; subst v; exact (G.loopless.irrefl _ huv).elim
        · subst u
          have hv_ne : v ≠ z := (G.ne_of_adj huv).symm
          dsimp only [col₁]
          simp only [Function.update_self, Function.update_of_ne hv_ne]
          intro heq
          exact hc_not (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, huv⟩, heq.symm⟩)
        · subst v
          have hu_ne : u ≠ z := G.ne_of_adj huv
          dsimp only [col₁]
          simp only [Function.update_self, Function.update_of_ne hu_ne]
          intro heq
          exact hc_not (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huS, G.symm.symm _ _ huv⟩, heq⟩)
        · have huz : u ≠ z := fun h => hz_not_seed (h ▸ huS)
          have hvz : v ≠ z := fun h => hz_not_seed (h ▸ hvS)
          dsimp only [col₁]
          simp only [Function.update_of_ne huz, Function.update_of_ne hvz]
          exact hprop u huS v hvS huv
      have hroot' : deg G w < Δ ∨ (deg G w ≤ Δ ∧ ∃ u₁ ∈ seed', ∃ u₂ ∈ seed', u₁ ≠ u₂ ∧
          G.Adj w u₁ ∧ G.Adj w u₂ ∧ col₁ u₁ = col₁ u₂) := by
        rcases hroot with hlt | ⟨hle, u₁, hu₁, u₂, hu₂, hne12, hadj1, hadj2, hcol12⟩
        · exact Or.inl hlt
        · right
          refine ⟨hle, u₁, Finset.mem_insert_of_mem hu₁, u₂, Finset.mem_insert_of_mem hu₂,
            hne12, hadj1, hadj2, ?_⟩
          have h1z : u₁ ≠ z := fun h => hz_not_seed (h ▸ hu₁)
          have h2z : u₂ ≠ z := fun h => hz_not_seed (h ▸ hu₂)
          dsimp only [col₁]
          simp only [Function.update_of_ne h1z, Function.update_of_ne h2z, hcol12]
      have hR'_lt : R'.card < n := by
        rw [← hRcard, Finset.card_erase_of_mem hzR]; omega
      obtain ⟨col, hcol_prop, hcol_ext⟩ :=
        ih R'.card hR'_lt seed' R' col₁ rfl hdisj' hwR' hconn' hprop₁
          (fun x hx hxw => hdeg_rest x (Finset.mem_erase.mp hx).2 hxw) hroot'
      have hunion_eq : seed' ∪ R' = seed ∪ R := by
        ext x
        simp only [seed', R', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        by_cases hxz : x = z
        · subst hxz; simp [hzR]
        · simp [hxz]
      refine ⟨col, hunion_eq ▸ hcol_prop, fun x hx => ?_⟩
      rw [hcol_ext x (Finset.mem_insert_of_mem hx)]
      have hxz : x ≠ z := fun h => hz_not_seed (h ▸ hx)
      exact Function.update_of_ne hxz c col₀

/-! ### Part 3: Case 1 (Non-Regular) & Case 2 (Cut-Vertex) -/

/-- **Brooks Case 1 (Non-Regular)**: Any connected graph of max degree `≤ Δ` (`Δ ≥ 1`) with at least
    one vertex `w` of degree `< Δ` is `Δ`-colorable. -/
theorem brooks_of_not_regular {Δ : ℕ} (hΔ : 1 ≤ Δ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : IsConnectedOn G Finset.univ) (hdeg : ∀ v : V, deg G v ≤ Δ)
    {w : V} (hw : deg G w < Δ) :
    ∃ col : V → Fin Δ, IsProper G Δ col := by
  obtain ⟨col, hprop, _⟩ := greedy_color_to_root hΔ G (w := w)
    (Finset.univ : Finset V).card ∅ Finset.univ (fun _ => ⟨0, hΔ⟩)
    rfl (Finset.disjoint_empty_left _) (Finset.mem_univ w) hconn
    (fun _ h => by simp at h) (fun z _ _ => hdeg z) (Or.inl hw)
  exact ⟨col, fun u v huv => hprop u (by simp) v (by simp) huv⟩

/-- **Brooks Case 2 (Cut-Vertex)**: Any connected graph of max degree `≤ Δ` (`Δ ≥ 1`) that admits
    a cut-vertex `x` (so `Finset.univ.erase x` is NOT connected) is `Δ`-colorable. -/
theorem brooks_of_cut_vertex {Δ : ℕ} (hΔ : 1 ≤ Δ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : IsConnectedOn G Finset.univ) (hdeg : ∀ v : V, deg G v ≤ Δ)
    {x : V} (hcut : ¬ IsConnectedOn G (Finset.univ.erase x)) :
    ∃ col : V → Fin Δ, IsProper G Δ col := by
  classical
  -- Decompose V \ {x} into connected components of G - x!
  -- For each component C (represented by a vertex a ∈ V \ {x}), C ∪ {x} is connected and
  -- has deg_{C ∪ {x}}(x) < deg_G(x) ≤ Δ (since there is another component C' whose vertices
  -- must send an edge to x because G is connected)!
  -- Even simpler: pick a, b ∈ V \ {x} NOT reachable from each other in G - x; let C_a be the
  -- component of a in G - x, and R_a = (V \ {x}) \ C_a! Both C_a ∪ {x} and R_a ∪ {x} are
  -- connected? Wait: C_a ∪ {x} is connected, and R_a is a union of OTHER components, each
  -- connected to x, so R_a ∪ {x} IS ALSO CONNECTED!!
  -- WAIT A SECOND!! CHECK THAT!!
  -- Every vertex y ∈ R_a has a path to x in G; take the FIRST visit to x — it stays inside R_a
  -- (cannot enter C_a because C_a has NO edges to R_a!)! So R_a ∪ {x} IS CONNECTED TOO!!
  -- AND x has a neighbor in C_a AND a neighbor in R_a, so in BOTH G[C_a ∪ {x}] and G[R_a ∪ {x}],
  -- x has degree STRICTLY LESS THAN deg G x ≤ Δ!!
  -- Color C_a ∪ {x} (with seed = ∅, root = x) AND color R_a ∪ {x} (with seed = ∅, root = x),
  -- align their colors at x by swapping, and GLUE THEM TOGETHER!!
  unfold IsConnectedOn at hcut
  push Not at hcut
  obtain ⟨a, ha_er, b, hb_er, hnot_reach⟩ := hcut
  let U : Finset V := Finset.univ.erase x
  let C : Finset V := U.filter fun v => ReachOn G U a v
  let B : Finset V := U.filter fun v => ¬ ReachOn G U a v
  have haC : a ∈ C := Finset.mem_filter.mpr ⟨ha_er, .refl⟩
  have hbB : b ∈ B := Finset.mem_filter.mpr ⟨hb_er, hnot_reach⟩
  -- Key separation: NO edge between C and B!
  have hno_edge : ∀ u ∈ C, ∀ v ∈ B, ¬ G.Adj u v := by
    intro u hu v hv huv
    have huU := (Finset.mem_filter.mp hu).1
    have huR := (Finset.mem_filter.mp hu).2
    have hvU := (Finset.mem_filter.mp hv).1
    have hvNR := (Finset.mem_filter.mp hv).2
    exact hvNR (huR.tail ⟨huU, hvU, huv⟩)
  -- Helper: any vertex u ∈ U reaches x via a path that stays inside its own side (C ∪ {x} or B ∪ {x})!
  have hreach_side : ∀ (S : Finset V), S ⊆ U → (∀ u ∈ S, ∀ v ∈ U, G.Adj u v → v ∈ S) →
      ∀ u ∈ S, ReachOn G (insert x S) u x := by
    intro S hSU hclosed u huS
    obtain ⟨k, hwalk⟩ := reachOn_to_walkLenOn (Finset.mem_univ u) (hconn u (Finset.mem_univ u) x (Finset.mem_univ x))
    induction k generalizing u with
    | zero =>
      cases hwalk
      exact .refl
    | succ k ih =>
      cases hwalk with
      | @succ _ _ v _ _ _ huv hrest =>
        by_cases hvx : v = x
        · subst v
          exact Relation.ReflTransGen.single
            ⟨Finset.mem_insert_of_mem huS, Finset.mem_insert_self x S, huv⟩
        · have hvU : v ∈ U := Finset.mem_erase.mpr ⟨hvx, Finset.mem_univ v⟩
          have hvS : v ∈ S := hclosed u huS v hvU huv
          exact Relation.ReflTransGen.head
            ⟨Finset.mem_insert_of_mem huS, Finset.mem_insert_of_mem hvS, huv⟩ (ih v hvS hrest)
  have hC_closed : ∀ u ∈ C, ∀ v ∈ U, G.Adj u v → v ∈ C := fun u hu v hv huv =>
    Finset.mem_filter.mpr ⟨hv, (Finset.mem_filter.mp hu).2.tail ⟨(Finset.mem_filter.mp hu).1, hv, huv⟩⟩
  have hB_closed : ∀ u ∈ B, ∀ v ∈ U, G.Adj u v → v ∈ B := fun u hu v hv huv =>
    Finset.mem_filter.mpr ⟨hv, fun hr => (Finset.mem_filter.mp hu).2 (hr.tail ⟨hv, (Finset.mem_filter.mp hu).1, G.symm.symm _ _ huv⟩)⟩
  -- Hence both C ∪ {x} and B ∪ {x} are connected, AND x has a neighbor in C and a neighbor in B!
  have hconn_Cx : IsConnectedOn G (insert x C) := by
    intro u hu v hv
    have hto : ∀ z ∈ insert x C, ReachOn G (insert x C) z x := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzC
      · exact .refl
      · exact hreach_side C (Finset.filter_subset _ U) hC_closed z hzC
    exact (hto u hu).trans (reachOn_symm (hto v hv))
  have hconn_Bx : IsConnectedOn G (insert x B) := by
    intro u hu v hv
    have hto : ∀ z ∈ insert x B, ReachOn G (insert x B) z x := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzB
      · exact .refl
      · exact hreach_side B (Finset.filter_subset _ U) hB_closed z hzB
    exact (hto u hu).trans (reachOn_symm (hto v hv))
  have hnbr_in : ∀ (S : Finset V), S ⊆ U → S.Nonempty → IsConnectedOn G (insert x S) →
      ∃ y ∈ S, G.Adj x y := by
    intro S hSU ⟨s₀, hs₀⟩ hcs
    have hxs : x ∉ S := fun hx => (Finset.mem_erase.mp (hSU hx)).1 rfl
    obtain ⟨k, hw⟩ := reachOn_to_walkLenOn (Finset.mem_insert_self x S)
      (hcs x (Finset.mem_insert_self x S) s₀ (Finset.mem_insert_of_mem hs₀))
    induction k with
    | zero =>
      cases hw
      exact (hxs hs₀).elim
    | succ k ih =>
      cases hw with
      | @succ _ _ v _ _ hv hxv hrest =>
        rcases Finset.mem_insert.mp hv with hvx | hvS
        · subst hvx; exact (G.loopless.irrefl v hxv).elim
        · exact ⟨v, hvS, hxv⟩
  obtain ⟨yc, hycC, hxyc⟩ := hnbr_in C (Finset.filter_subset _ U) ⟨a, haC⟩ hconn_Cx
  obtain ⟨yb, hybB, hxyb⟩ := hnbr_in B (Finset.filter_subset _ U) ⟨b, hbB⟩ hconn_Bx
  -- Restrict G to G₁ (edges inside insert x C) and G₂ (edges inside insert x B), where deg_x < Δ!
  let G₁ : SimpleGraph V :=
    { Adj := fun u v => u ∈ insert x C ∧ v ∈ insert x C ∧ G.Adj u v
      symm := ⟨fun _ _ h => ⟨h.2.1, h.1, G.symm.symm _ _ h.2.2⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.2.2⟩ }
  let G₂ : SimpleGraph V :=
    { Adj := fun u v => u ∈ insert x B ∧ v ∈ insert x B ∧ G.Adj u v
      symm := ⟨fun _ _ h => ⟨h.2.1, h.1, G.symm.symm _ _ h.2.2⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.2.2⟩ }
  have hdeg1_le : ∀ v : V, deg G₁ v ≤ deg G v := fun v =>
    Finset.card_le_card fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.2.2
  have hdeg2_le : ∀ v : V, deg G₂ v ≤ deg G v := fun v =>
    Finset.card_le_card fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.2.2
  have hdeg1_x : deg G₁ x < Δ := by
    have hyb_not : yb ∉ insert x C := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hybB).1).1,
        fun h => (Finset.mem_filter.mp hybB).2 (Finset.mem_filter.mp h).2⟩
    have hsub : insert yb (Finset.univ.filter fun w => G₁.Adj x w) ⊆ Finset.univ.filter fun w => G.Adj x w := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxyb⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw').2.2.2⟩
    have hnot_in : yb ∉ Finset.univ.filter fun w => G₁.Adj x w := fun h =>
      hyb_not (Finset.mem_filter.mp h).2.2.1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot_in] at hc
    have hdegx := hdeg x
    unfold deg at hdegx ⊢
    omega
  have hdeg2_x : deg G₂ x < Δ := by
    have hyc_not : yc ∉ insert x B := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hycC).1).1,
        fun h => (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hycC).2⟩
    have hsub : insert yc (Finset.univ.filter fun w => G₂.Adj x w) ⊆ Finset.univ.filter fun w => G.Adj x w := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxyc⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw').2.2.2⟩
    have hnot_in : yc ∉ Finset.univ.filter fun w => G₂.Adj x w := fun h =>
      hyc_not (Finset.mem_filter.mp h).2.2.1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot_in] at hc
    have hdegx := hdeg x
    unfold deg at hdegx ⊢
    omega
  have hconn1 : IsConnectedOn G₁ (insert x C) := fun u hu v hv =>
    (hconn_Cx u hu v hv).head_induction_on .refl fun hab _ ih =>
      Relation.ReflTransGen.head ⟨hab.1, hab.2.1, hab.1, hab.2.1, hab.2.2⟩ ih
  have hconn2 : IsConnectedOn G₂ (insert x B) := fun u hu v hv =>
    (hconn_Bx u hu v hv).head_induction_on .refl fun hab _ ih =>
      Relation.ReflTransGen.head ⟨hab.1, hab.2.1, hab.1, hab.2.1, hab.2.2⟩ ih
  obtain ⟨col₁, hcol₁, _⟩ := greedy_color_to_root hΔ G₁ (w := x)
    (insert x C).card ∅ (insert x C) (fun _ => ⟨0, hΔ⟩)
    rfl (Finset.disjoint_empty_left _) (Finset.mem_insert_self x C) hconn1
    (fun _ h => by simp at h) (fun z _ _ => le_trans (hdeg1_le z) (hdeg z)) (Or.inl hdeg1_x)
  obtain ⟨col₂, hcol₂, _⟩ := greedy_color_to_root hΔ G₂ (w := x)
    (insert x B).card ∅ (insert x B) (fun _ => ⟨0, hΔ⟩)
    rfl (Finset.disjoint_empty_left _) (Finset.mem_insert_self x B) hconn2
    (fun _ h => by simp at h) (fun z _ _ => le_trans (hdeg2_le z) (hdeg z)) (Or.inl hdeg2_x)
  -- Permute col₂ so col₂'(x) = col₁(x), and glue on C vs B ∪ {x}!
  let σ : Equiv.Perm (Fin Δ) := Equiv.swap (col₂ x) (col₁ x)
  let col : V → Fin Δ := fun v => if v ∈ C then col₁ v else σ (col₂ v)
  have hx_not_C : x ∉ C := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hcol_x : col x = col₁ x := by
    dsimp only [col, σ]
    simp [hx_not_C]
  refine ⟨col, fun u v huv => ?_⟩
  by_cases hux : u = x
  · subst hux
    have hvU : v ∈ U := Finset.mem_erase.mpr ⟨(G.ne_of_adj huv).symm, Finset.mem_univ v⟩
    by_cases hvC : v ∈ C
    · rw [hcol_x]
      dsimp only [col]; simp only [hvC, ↓reduceIte]
      exact hcol₁ u (by simp) v (by simp [hvC]) ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hvC, huv⟩
    · have hvB : v ∈ B := Finset.mem_filter.mpr ⟨hvU, fun hr => hvC (Finset.mem_filter.mpr ⟨hvU, hr⟩)⟩
      dsimp only [col]; simp only [hx_not_C, hvC, ↓reduceIte]
      exact fun heq => hcol₂ u (by simp) v (by simp [hvB])
        ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hvB, huv⟩ (σ.injective heq)
  · by_cases hvx : v = x
    · subst hvx
      have huU : u ∈ U := Finset.mem_erase.mpr ⟨hux, Finset.mem_univ u⟩
      by_cases huC : u ∈ C
      · rw [hcol_x]
        dsimp only [col]; simp only [huC, ↓reduceIte]
        exact hcol₁ u (by simp [huC]) v (by simp) ⟨Finset.mem_insert_of_mem huC, Finset.mem_insert_self _ _, huv⟩
      · have huB : u ∈ B := Finset.mem_filter.mpr ⟨huU, fun hr => huC (Finset.mem_filter.mpr ⟨huU, hr⟩)⟩
        dsimp only [col]; simp only [hx_not_C, huC, ↓reduceIte]
        exact fun heq => hcol₂ u (by simp [huB]) v (by simp)
          ⟨Finset.mem_insert_of_mem huB, Finset.mem_insert_self _ _, huv⟩ (σ.injective heq)
    · have huU : u ∈ U := Finset.mem_erase.mpr ⟨hux, Finset.mem_univ u⟩
      have hvU : v ∈ U := Finset.mem_erase.mpr ⟨hvx, Finset.mem_univ v⟩
      by_cases huC : u ∈ C <;> by_cases hvC : v ∈ C
      · dsimp only [col]; simp only [huC, hvC, ↓reduceIte]
        exact hcol₁ u (by simp [huC]) v (by simp [hvC])
          ⟨Finset.mem_insert_of_mem huC, Finset.mem_insert_of_mem hvC, huv⟩
      · have hvB : v ∈ B := Finset.mem_filter.mpr ⟨hvU, fun hr => hvC (Finset.mem_filter.mpr ⟨hvU, hr⟩)⟩
        exact (hno_edge u huC v hvB huv).elim
      · have huB : u ∈ B := Finset.mem_filter.mpr ⟨huU, fun hr => huC (Finset.mem_filter.mpr ⟨huU, hr⟩)⟩
        exact (hno_edge v hvC u huB (G.symm.symm _ _ huv)).elim
      · have huB : u ∈ B := Finset.mem_filter.mpr ⟨huU, fun hr => huC (Finset.mem_filter.mpr ⟨huU, hr⟩)⟩
        have hvB : v ∈ B := Finset.mem_filter.mpr ⟨hvU, fun hr => hvC (Finset.mem_filter.mpr ⟨hvU, hr⟩)⟩
        dsimp only [col]; simp only [huC, hvC, ↓reduceIte]
        exact fun heq => hcol₂ u (by simp [huB]) v (by simp [hvB])
          ⟨Finset.mem_insert_of_mem huB, Finset.mem_insert_of_mem hvB, huv⟩ (σ.injective heq)

/-! ### Part 4: Finding a Cherry `(u, v, w)` in 2-Connected `Δ`-Regular Non-Complete Graphs -/

/-- Helper: in any connected graph `H` on `S : Finset V`, if `H` has a cut-vertex `c₀ ∈ S` and
    `A ⊆ S` is a forbidden set such that some component `C₀` of `H - c₀` is disjoint from `A`,
    then there exists a cut-vertex `c ∈ S` and a component `C` of `H - c` disjoint from `A`
    such that for EVERY `u ∈ C`, `S.erase u` is STILL connected! -/
private lemma exists_minimal_end_component {G : SimpleGraph V} {S A : Finset V}
    (hconn : IsConnectedOn G S)
    (hex : ∃ (c : V) (C : Finset V), c ∈ S ∧ C.Nonempty ∧ C ⊆ S.erase c ∧
      Disjoint C A ∧
      (∀ u ∈ C, ∀ v ∈ S.erase c, G.Adj u v → v ∈ C) ∧
      IsConnectedOn G C ∧ (S.erase c \ C).Nonempty) :
    ∃ (c : V) (C : Finset V), c ∈ S ∧ C.Nonempty ∧ C ⊆ S.erase c ∧
      Disjoint C A ∧
      (∀ u ∈ C, ∀ v ∈ S.erase c, G.Adj u v → v ∈ C) ∧
      IsConnectedOn G C ∧ (S.erase c \ C).Nonempty ∧
      (∀ u ∈ C, IsConnectedOn G (S.erase u)) := by
  classical
  let Good : ℕ → Prop := fun k =>
    ∃ (c : V) (C : Finset V), C.card = k ∧ c ∈ S ∧ C.Nonempty ∧ C ⊆ S.erase c ∧
      Disjoint C A ∧
      (∀ u ∈ C, ∀ v ∈ S.erase c, G.Adj u v → v ∈ C) ∧
      IsConnectedOn G C ∧ (S.erase c \ C).Nonempty
  have hgood_ex : ∃ k : ℕ, Good k := by
    obtain ⟨c, C, h1, h2, h3, h4, h5, h6, h7⟩ := hex
    exact ⟨C.card, c, C, rfl, h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨c, C, hCcard, hcS, hCne, hCsub, hCdisj, hCclosed, hCconn, hrest_ne⟩ :=
    Nat.find_spec hgood_ex
  refine ⟨c, C, hcS, hCne, hCsub, hCdisj, hCclosed, hCconn, hrest_ne, fun u huC => ?_⟩
  by_contra hnot
  have huS : u ∈ S := (Finset.mem_erase.mp (hCsub huC)).2
  have huc : u ≠ c := (Finset.mem_erase.mp (hCsub huC)).1
  have hc_in_Su : c ∈ S.erase u := Finset.mem_erase.mpr ⟨huc.symm, hcS⟩
  unfold IsConnectedOn at hnot
  push Not at hnot
  obtain ⟨a, haSu, b, hbSu, hnot_ab⟩ := hnot
  have hex_unreach : ∃ d₀ ∈ S.erase u, ¬ ReachOn G (S.erase u) c d₀ := by
    by_cases ha : ReachOn G (S.erase u) c a
    · exact ⟨b, hbSu, fun hb => hnot_ab ((reachOn_symm ha).trans hb)⟩
    · exact ⟨a, haSu, ha⟩
  obtain ⟨d₀, hd₀Su, hd₀_unreach⟩ := hex_unreach
  let D : Finset V := (S.erase u).filter fun z => ReachOn G (S.erase u) d₀ z
  have hd₀D : d₀ ∈ D := Finset.mem_filter.mpr ⟨hd₀Su, .refl⟩
  have hDsub : D ⊆ S.erase u := Finset.filter_subset _ _
  have hDclosed : ∀ z ∈ D, ∀ v ∈ S.erase u, G.Adj z v → v ∈ D := fun z hz v hv hzv =>
    Finset.mem_filter.mpr ⟨hv, (Finset.mem_filter.mp hz).2.tail ⟨(Finset.mem_filter.mp hz).1, hv, hzv⟩⟩
  have hDconn : IsConnectedOn G D := by
    intro y₁ hy₁ y₂ hy₂
    have hto : ∀ z ∈ D, ReachOn G D d₀ z := by
      intro z hz
      have hr := (Finset.mem_filter.mp hz).2
      induction hr with
      | refl => exact .refl
      | @tail p q hrp hpq ih =>
        have hpD : p ∈ D := Finset.mem_filter.mpr ⟨hpq.1, hrp⟩
        have hqD : q ∈ D := Finset.mem_filter.mpr ⟨hpq.2.1, hrp.tail hpq⟩
        exact (ih hpD).tail ⟨hpD, hqD, hpq.2.2⟩
    exact (reachOn_symm (hto y₁ hy₁)).trans (hto y₂ hy₂)
  -- Every vertex in S \ C reaches c inside S.erase u (avoiding C altogether)!
  have houtside_reaches_c : ∀ w ∈ S, w ∉ C → ReachOn G (S.erase u) w c := by
    intro w hwS hwNotC
    obtain ⟨k, hwalk⟩ := reachOn_to_walkLenOn hwS (hconn w hwS c hcS)
    induction k generalizing w with
    | zero =>
      cases hwalk
      exact .refl
    | succ k ih =>
      by_cases hwc : w = c
      · subst hwc; exact .refl
      · cases hwalk with
        | @succ _ _ v _ _ hvS hwv hrest =>
          have hwu : w ≠ u := fun h => hwNotC (h ▸ huC)
          have hwSu : w ∈ S.erase u := Finset.mem_erase.mpr ⟨hwu, hwS⟩
          by_cases hvc : v = c
          · subst hvc
            exact Relation.ReflTransGen.single ⟨hwSu, hc_in_Su, hwv⟩
          · have hvNotC : v ∉ C := fun hvC =>
              hwNotC (hCclosed v hvC w (Finset.mem_erase.mpr ⟨hwc, hwS⟩) (G.symm.symm _ _ hwv))
            have hvu : v ≠ u := fun h => hvNotC (h ▸ huC)
            have hvSu : v ∈ S.erase u := Finset.mem_erase.mpr ⟨hvu, hvS⟩
            exact Relation.ReflTransGen.head ⟨hwSu, hvSu, hwv⟩ (ih v hvS hvNotC hrest)
  -- Hence D ⊆ C.erase u!
  have hDsubC : D ⊆ C.erase u := by
    intro z hzD
    have hzSu := (Finset.mem_filter.mp hzD).1
    have hzd₀ := (Finset.mem_filter.mp hzD).2
    have hzu : z ≠ u := (Finset.mem_erase.mp hzSu).1
    have hzS : z ∈ S := (Finset.mem_erase.mp hzSu).2
    refine Finset.mem_erase.mpr ⟨hzu, ?_⟩
    by_contra hzNotC
    have hzc : ReachOn G (S.erase u) z c := houtside_reaches_c z hzS hzNotC
    exact hd₀_unreach (reachOn_symm (hzd₀.trans hzc))
  have hDcard_lt : D.card < Nat.find hgood_ex := by
    rw [← hCcard]
    calc D.card ≤ (C.erase u).card := Finset.card_le_card hDsubC
      _ < C.card := Finset.card_erase_lt_of_mem huC
  have hDdisj : Disjoint D A :=
    Finset.disjoint_of_subset_left (hDsubC.trans (Finset.erase_subset u C)) hCdisj
  have hc_not_D : c ∉ D := fun hcD =>
    (Finset.mem_erase.mp (hCsub (Finset.mem_erase.mp (hDsubC hcD)).2)).1 rfl
  have hDrest : (S.erase u \ D).Nonempty := ⟨c, Finset.mem_sdiff.mpr ⟨hc_in_Su, hc_not_D⟩⟩
  exact Nat.find_min hgood_ex hDcard_lt
    ⟨u, D, rfl, huS, ⟨d₀, hd₀D⟩, hDsub, hDdisj, hDclosed, hDconn, hDrest⟩

/-- **Existence of a Cherry `(u, v, w)` in 2-Connected `Δ`-Regular Non-Complete Graphs (`Δ ≥ 3`)**:
    There exist `u, v, w : V` such that `u ≠ v`, `G.Adj w u`, `G.Adj w v`, `¬ G.Adj u v`,
    and `IsConnectedOn G ((Finset.univ.erase u).erase v)`. -/
theorem exists_cherry_of_two_connected {Δ : ℕ} (hΔ : 3 ≤ Δ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : IsConnectedOn G Finset.univ)
    (h2conn : ∀ x : V, IsConnectedOn G (Finset.univ.erase x))
    (hreg : ∀ v : V, deg G v = Δ)
    (hnot_complete : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b) :
    ∃ u v w : V, u ≠ v ∧ G.Adj w u ∧ G.Adj w v ∧ ¬ G.Adj u v ∧
      IsConnectedOn G ((Finset.univ.erase u).erase v) := by
  classical
  -- Step 1: Pick any vertex x that has a vertex at distance 2 (exists since G is connected & not complete!).
  have hex_dist2 : ∃ x y w : V, x ≠ y ∧ G.Adj w x ∧ G.Adj w y ∧ ¬ G.Adj x y := by
    obtain ⟨a, b, hab, hnab⟩ := hnot_complete
    obtain ⟨k, hwalk⟩ := reachOn_to_walkLenOn (Finset.mem_univ a) (hconn a (Finset.mem_univ a) b (Finset.mem_univ b))
    have haux : ∀ (k : ℕ) (a b : V), a ≠ b → ¬ G.Adj a b → WalkLenOn G Finset.univ k a b →
        ∃ x y w : V, x ≠ y ∧ G.Adj w x ∧ G.Adj w y ∧ ¬ G.Adj x y := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro a b hab hnab hw
        cases hw with
        | zero => exact (hab rfl).elim
        | @succ k₁ _ v _ _ _ hav hrest =>
          cases hrest with
          | zero => exact (hnab hav).elim
          | @succ k₂ _ z _ _ _ hvz hrest' =>
            by_cases haz : G.Adj a z
            · exact ih (k₂ + 1) (by omega) a b hab hnab
                (.succ (Finset.mem_univ a) (Finset.mem_univ z) haz hrest')
            · by_cases heq : a = z
              · subst heq
                exact ih k₂ (by omega) a b hab hnab hrest'
              · exact ⟨a, z, v, heq, G.symm.symm _ _ hav, hvz, haz⟩
    exact haux k a b hab hnab hwalk
  obtain ⟨x₀, y₀, w₀, hx₀y₀, hw₀x₀, hw₀y₀, hnx₀y₀⟩ := hex_dist2
  -- Case A: G - x₀ is STILL 2-connected!
  by_cases h2sub : ∀ y ∈ Finset.univ.erase x₀, IsConnectedOn G ((Finset.univ.erase x₀).erase y)
  · exact ⟨x₀, y₀, w₀, hx₀y₀, hw₀x₀, hw₀y₀, hnx₀y₀,
      h2sub y₀ (Finset.mem_erase.mpr ⟨hx₀y₀.symm, Finset.mem_univ y₀⟩)⟩
  · -- Case B: H = G - x₀ has a cut-vertex!
    push Not at h2sub
    obtain ⟨c₀, hc₀S, hcut₀⟩ := h2sub
    let S : Finset V := Finset.univ.erase x₀
    have hSconn : IsConnectedOn G S := h2conn x₀
    have hcomp_of_cut : ∀ (c : V), c ∈ S → ¬ IsConnectedOn G (S.erase c) →
        ∃ (C₁ C₂ : Finset V),
          C₁.Nonempty ∧ C₂.Nonempty ∧ C₁ ⊆ S.erase c ∧ C₂ ⊆ S.erase c ∧ Disjoint C₁ C₂ ∧
          (∀ u ∈ C₁, ∀ v ∈ S.erase c, G.Adj u v → v ∈ C₁) ∧
          (∀ u ∈ C₂, ∀ v ∈ S.erase c, G.Adj u v → v ∈ C₂) ∧
          IsConnectedOn G C₁ ∧ IsConnectedOn G C₂ := by
      intro c _ hnc
      unfold IsConnectedOn at hnc
      push Not at hnc
      obtain ⟨p₁, hp₁, p₂, hp₂, hnp⟩ := hnc
      let C₁ := (S.erase c).filter fun z => ReachOn G (S.erase c) p₁ z
      let C₂ := (S.erase c).filter fun z => ReachOn G (S.erase c) p₂ z
      have hconn_comp : ∀ p ∈ S.erase c,
          IsConnectedOn G ((S.erase c).filter fun z => ReachOn G (S.erase c) p z) := by
        intro p _ u hu v hv
        have hto : ∀ z ∈ (S.erase c).filter fun z => ReachOn G (S.erase c) p z,
            ReachOn G ((S.erase c).filter fun z => ReachOn G (S.erase c) p z) p z := by
          intro z hz
          have hr := (Finset.mem_filter.mp hz).2
          induction hr with
          | refl => exact .refl
          | @tail a b hra hab ih =>
            have ha_mem : a ∈ (S.erase c).filter fun z => ReachOn G (S.erase c) p z :=
              Finset.mem_filter.mpr ⟨hab.1, hra⟩
            have hb_mem : b ∈ (S.erase c).filter fun z => ReachOn G (S.erase c) p z :=
              Finset.mem_filter.mpr ⟨hab.2.1, hra.tail hab⟩
            exact (ih ha_mem).tail ⟨ha_mem, hb_mem, hab.2.2⟩
        exact (reachOn_symm (hto u hu)).trans (hto v hv)
      refine ⟨C₁, C₂, ⟨p₁, Finset.mem_filter.mpr ⟨hp₁, .refl⟩⟩, ⟨p₂, Finset.mem_filter.mpr ⟨hp₂, .refl⟩⟩,
        Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_, ?_, hconn_comp p₁ hp₁, hconn_comp p₂ hp₂⟩
      · rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        exact hnp ((Finset.mem_filter.mp hz₁).2.trans (reachOn_symm (Finset.mem_filter.mp hz₂).2))
      · intro u hu v hv huv
        exact Finset.mem_filter.mpr ⟨hv, (Finset.mem_filter.mp hu).2.tail ⟨(Finset.mem_filter.mp hu).1, hv, huv⟩⟩
      · intro u hu v hv huv
        exact Finset.mem_filter.mpr ⟨hv, (Finset.mem_filter.mp hu).2.tail ⟨(Finset.mem_filter.mp hu).1, hv, huv⟩⟩
    obtain ⟨C₀, C₀', hC₀ne, hC₀'ne, hC₀sub, hC₀'sub, hC₀disj, hC₀cl, _, hC₀conn, _⟩ :=
      hcomp_of_cut c₀ hc₀S hcut₀
    -- First minimal end-component (c₁, C₁) (with A = ∅)!
    have hrest₀ : (S.erase c₀ \ C₀).Nonempty := by
      obtain ⟨z, hz⟩ := hC₀'ne
      exact ⟨z, Finset.mem_sdiff.mpr ⟨hC₀'sub hz, Finset.disjoint_right.mp hC₀disj hz⟩⟩
    obtain ⟨c₁, C₁, hc₁S, hC₁ne, hC₁sub, _, hC₁cl, hC₁conn, hrest₁, hC₁_noncut⟩ :=
      exists_minimal_end_component hSconn ⟨c₀, C₀, hc₀S, hC₀ne, hC₀sub, Finset.disjoint_empty_right _, hC₀cl, hC₀conn, hrest₀⟩
    -- Build a component C₁' of S - c₁ disjoint from insert c₁ C₁ to seed the second minimal end-component!
    obtain ⟨p₁, hp₁_sdiff⟩ := hrest₁
    have hp₁Sc₁ : p₁ ∈ S.erase c₁ := (Finset.mem_sdiff.mp hp₁_sdiff).1
    have hp₁NotC₁ : p₁ ∉ C₁ := (Finset.mem_sdiff.mp hp₁_sdiff).2
    let C₁' : Finset V := (S.erase c₁).filter fun z => ReachOn G (S.erase c₁) p₁ z
    have hC₁'ne : C₁'.Nonempty := ⟨p₁, Finset.mem_filter.mpr ⟨hp₁Sc₁, .refl⟩⟩
    have hC₁'sub : C₁' ⊆ S.erase c₁ := Finset.filter_subset _ _
    have hC₁'cl : ∀ a ∈ C₁', ∀ b ∈ S.erase c₁, G.Adj a b → b ∈ C₁' := fun a ha b hb hab =>
      Finset.mem_filter.mpr ⟨hb, (Finset.mem_filter.mp ha).2.tail ⟨(Finset.mem_filter.mp ha).1, hb, hab⟩⟩
    have hC₁'conn : IsConnectedOn G C₁' := by
      intro y₁ hy₁ y₂ hy₂
      have hto : ∀ z ∈ C₁', ReachOn G C₁' p₁ z := by
        intro z hz
        have hr := (Finset.mem_filter.mp hz).2
        induction hr with
        | refl => exact .refl
        | @tail a b hra hab ih =>
          have ha_mem : a ∈ C₁' := Finset.mem_filter.mpr ⟨hab.1, hra⟩
          exact (ih ha_mem).tail ⟨ha_mem,
            Finset.mem_filter.mpr ⟨hab.2.1, hra.tail hab⟩, hab.2.2⟩
      exact (reachOn_symm (hto y₁ hy₁)).trans (hto y₂ hy₂)
    have hC₁'disj : Disjoint C₁' (insert c₁ C₁) := by
      rw [Finset.disjoint_left]
      intro z hz' hzA
      rcases Finset.mem_insert.mp hzA with rfl | hzC₁
      · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hz').1).1 rfl
      · have hreach := reachOn_symm (Finset.mem_filter.mp hz').2
        have hstay : ∀ w, ReachOn G (S.erase c₁) z w → w ∈ C₁ := by
          intro w hr
          induction hr with
          | refl => exact hzC₁
          | @tail a b _ hab ih => exact hC₁cl a ih b hab.2.1 hab.2.2
        exact hp₁NotC₁ (hstay p₁ hreach)
    have hrest₁' : (S.erase c₁ \ C₁').Nonempty := by
      obtain ⟨q₁, hq₁C₁⟩ := hC₁ne
      exact ⟨q₁, Finset.mem_sdiff.mpr ⟨hC₁sub hq₁C₁,
        fun hq₁' => Finset.disjoint_left.mp hC₁'disj hq₁' (Finset.mem_insert_of_mem hq₁C₁)⟩⟩
    -- Second minimal end-component (c₂, C₂) disjoint from A = insert c₁ C₁!
    obtain ⟨c₂, C₂, hc₂S, hC₂ne, hC₂sub, hC₂disjA, hC₂cl, hC₂conn, hrest₂, hC₂_noncut⟩ :=
      exists_minimal_end_component hSconn
        ⟨c₁, C₁', hc₁S, hC₁'ne, hC₁'sub, hC₁'disj, hC₁'cl, hC₁'conn, hrest₁'⟩
    have hC₂disjC₁ : Disjoint C₂ C₁ :=
      Finset.disjoint_of_subset_right (Finset.subset_insert c₁ C₁) hC₂disjA
    have hc₁_not_C₂ : c₁ ∉ C₂ :=
      fun h => Finset.disjoint_left.mp hC₂disjA h (Finset.mem_insert_self c₁ C₁)
    -- c₂ is a cut-vertex of S, so c₂ ∉ C₁ (since every vertex of C₁ is a non-cut-vertex of S)!
    have hc₂_not_C₁ : c₂ ∉ C₁ := by
      intro hc₂C₁
      have hconn_c₂ : IsConnectedOn G (S.erase c₂) := hC₁_noncut c₂ hc₂C₁
      obtain ⟨q₂, hq₂C₂⟩ := hC₂ne
      obtain ⟨r₂, hr₂_sdiff⟩ := hrest₂
      have hr₂Sc₂ : r₂ ∈ S.erase c₂ := (Finset.mem_sdiff.mp hr₂_sdiff).1
      have hr₂NotC₂ : r₂ ∉ C₂ := (Finset.mem_sdiff.mp hr₂_sdiff).2
      have hreach := hconn_c₂ q₂ (hC₂sub hq₂C₂) r₂ hr₂Sc₂
      have hstay : ∀ w, ReachOn G (S.erase c₂) q₂ w → w ∈ C₂ := by
        intro w hr
        induction hr with
        | refl => exact hq₂C₂
        | @tail a b _ hab ih => exact hC₂cl a ih b hab.2.1 hab.2.2
      exact hr₂NotC₂ (hstay r₂ hreach)
    -- Helper: because G is 2-connected, x₀ has a neighbor inside any closed nonempty component C of S - c!
    have hx₀_nbr' : ∀ (c : V) (C : Finset V), c ∈ S → C.Nonempty → C ⊆ S.erase c →
        (∀ a ∈ C, ∀ b ∈ S.erase c, G.Adj a b → b ∈ C) → ∃ y ∈ C, G.Adj x₀ y := by
      intro c C hcS ⟨q, hqC⟩ hCsub hCcl
      have hxc : x₀ ≠ c := (Finset.mem_erase.mp hcS).1.symm
      have hx_er : x₀ ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hxc, Finset.mem_univ x₀⟩
      have hq_er : q ∈ Finset.univ.erase c :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hCsub hqC)).1, Finset.mem_univ q⟩
      obtain ⟨k, hw⟩ := reachOn_to_walkLenOn hq_er (h2conn c q hq_er x₀ hx_er)
      induction k generalizing q with
      | zero =>
        cases hw
        exact ((Finset.mem_erase.mp (Finset.mem_erase.mp (hCsub hqC)).2).1 rfl).elim
      | succ k ih =>
        cases hw with
        | @succ _ _ r _ _ hr_er hqr hrest =>
          by_cases hrx : r = x₀
          · subst hrx
            exact ⟨q, hqC, G.symm.symm _ _ hqr⟩
          · have hrSc : r ∈ S.erase c :=
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr_er).1,
                Finset.mem_erase.mpr ⟨hrx, Finset.mem_univ r⟩⟩
            exact ih r (hCcl q hqC r hrSc hqr) hr_er hrest
    obtain ⟨u, huC₁, hx₀u⟩ := hx₀_nbr' c₁ C₁ hc₁S hC₁ne hC₁sub hC₁cl
    obtain ⟨v, hvC₂, hx₀v⟩ := hx₀_nbr' c₂ C₂ hc₂S hC₂ne hC₂sub hC₂cl
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hC₂disjC₁ (h ▸ hvC₂) huC₁
    have hvSc₁ : v ∈ S.erase c₁ :=
      Finset.mem_erase.mpr ⟨fun h => hc₁_not_C₂ (h ▸ hvC₂), (Finset.mem_erase.mp (hC₂sub hvC₂)).2⟩
    have hnuv : ¬ G.Adj u v := fun hadj =>
      Finset.disjoint_left.mp hC₂disjC₁ hvC₂ (hC₁cl u huC₁ v hvSc₁ hadj)
    -- Now prove T := (Finset.univ.erase u).erase v is connected!
    let T : Finset V := (Finset.univ.erase u).erase v
    let M : Finset V := (S.erase u).erase v
    have hMsubT : M ⊆ T := fun z hz => by
      have h1 := Finset.mem_erase.mp hz
      have h2 := Finset.mem_erase.mp h1.2
      exact Finset.mem_erase.mpr ⟨h1.1, Finset.mem_erase.mpr ⟨h2.1, Finset.mem_univ z⟩⟩
    have hc₁M : c₁ ∈ M := Finset.mem_erase.mpr
      ⟨fun h => hc₁_not_C₂ (h ▸ hvC₂),
       Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hC₁sub huC₁)).1.symm, hc₁S⟩⟩
    have hc₂M : c₂ ∈ M := Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp (hC₂sub hvC₂)).1.symm,
       Finset.mem_erase.mpr ⟨fun h => hc₂_not_C₁ (h ▸ huC₁), hc₂S⟩⟩
    -- (1) Every z ∈ C₁.erase u reaches c₁ inside M!
    have hC₁_to_c₁ : ∀ z ∈ C₁.erase u, ReachOn G M z c₁ := by
      intro z hz
      have hzu : z ≠ u := (Finset.mem_erase.mp hz).1
      have hzC₁ : z ∈ C₁ := (Finset.mem_erase.mp hz).2
      have hzSu : z ∈ S.erase u := Finset.mem_erase.mpr ⟨hzu, (Finset.mem_erase.mp (hC₁sub hzC₁)).2⟩
      have hc₁Su : c₁ ∈ S.erase u := (Finset.mem_erase.mp hc₁M).2
      obtain ⟨k, hw⟩ := reachOn_to_walkLenOn hzSu (hC₁_noncut u huC₁ z hzSu c₁ hc₁Su)
      induction k generalizing z with
      | zero =>
        cases hw
        exact .refl
      | succ k ih =>
        cases hw with
        | @succ _ _ r _ _ hrSu hzr hrest =>
          have hzv : z ≠ v := fun h => Finset.disjoint_left.mp hC₂disjC₁ (h ▸ hvC₂) hzC₁
          have hzM : z ∈ M := Finset.mem_erase.mpr ⟨hzv, hzSu⟩
          by_cases hrc₁ : r = c₁
          · subst hrc₁
            exact Relation.ReflTransGen.single ⟨hzM, hc₁M, hzr⟩
          · have hrSc₁ : r ∈ S.erase c₁ :=
              Finset.mem_erase.mpr ⟨hrc₁, (Finset.mem_erase.mp hrSu).2⟩
            have hrC₁ : r ∈ C₁ := hC₁cl z hzC₁ r hrSc₁ hzr
            have hru : r ≠ u := (Finset.mem_erase.mp hrSu).1
            have hrv : r ≠ v := fun h => Finset.disjoint_left.mp hC₂disjC₁ (h ▸ hvC₂) hrC₁
            have hrM : r ∈ M := Finset.mem_erase.mpr ⟨hrv, hrSu⟩
            exact Relation.ReflTransGen.head ⟨hzM, hrM, hzr⟩
              (ih r (Finset.mem_erase.mpr ⟨hru, hrC₁⟩) hru hrC₁ hrSu hrest)
    -- (2) Every z ∈ C₂.erase v reaches c₂ inside M!
    have hC₂_to_c₂ : ∀ z ∈ C₂.erase v, ReachOn G M z c₂ := by
      intro z hz
      have hzv : z ≠ v := (Finset.mem_erase.mp hz).1
      have hzC₂ : z ∈ C₂ := (Finset.mem_erase.mp hz).2
      have hzSv : z ∈ S.erase v := Finset.mem_erase.mpr ⟨hzv, (Finset.mem_erase.mp (hC₂sub hzC₂)).2⟩
      have hc₂Sv : c₂ ∈ S.erase v :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hC₂sub hvC₂)).1.symm, hc₂S⟩
      obtain ⟨k, hw⟩ := reachOn_to_walkLenOn hzSv (hC₂_noncut v hvC₂ z hzSv c₂ hc₂Sv)
      induction k generalizing z with
      | zero =>
        cases hw
        exact .refl
      | succ k ih =>
        cases hw with
        | @succ _ _ r _ _ hrSv hzr hrest =>
          have hzu : z ≠ u := fun h => Finset.disjoint_left.mp hC₂disjC₁ hzC₂ (h ▸ huC₁)
          have hzM : z ∈ M := Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, (Finset.mem_erase.mp hzSv).2⟩⟩
          by_cases hrc₂ : r = c₂
          · subst hrc₂
            exact Relation.ReflTransGen.single ⟨hzM, hc₂M, hzr⟩
          · have hrSc₂ : r ∈ S.erase c₂ :=
              Finset.mem_erase.mpr ⟨hrc₂, (Finset.mem_erase.mp hrSv).2⟩
            have hrC₂ : r ∈ C₂ := hC₂cl z hzC₂ r hrSc₂ hzr
            have hrv : r ≠ v := (Finset.mem_erase.mp hrSv).1
            have hru : r ≠ u := fun h => Finset.disjoint_left.mp hC₂disjC₁ hrC₂ (h ▸ huC₁)
            have hrM : r ∈ M := Finset.mem_erase.mpr ⟨hrv, Finset.mem_erase.mpr ⟨hru, (Finset.mem_erase.mp hrSv).2⟩⟩
            exact Relation.ReflTransGen.head ⟨hzM, hrM, hzr⟩
              (ih r (Finset.mem_erase.mpr ⟨hrv, hrC₂⟩) hrv hrC₂ hrSv hrest)
    -- (3) Exit lemma for C₂: any walk in S from q ∈ C₂ to c₁ ∉ C₂ passes through c₂ in strictly fewer steps!
    have hexit_C₂ : ∀ (m : ℕ) (q : V), q ∈ C₂ → WalkLenOn G S m q c₁ →
        ∃ m' < m, WalkLenOn G S m' c₂ c₁ := by
      intro m
      induction m with
      | zero =>
        intro q hqC₂ hw
        cases hw
        exact (hc₁_not_C₂ hqC₂).elim
      | succ m ih =>
        intro q hqC₂ hw
        cases hw with
        | @succ _ _ r _ _ hrS hqr hrest =>
          by_cases hrc₂ : r = c₂
          · subst hrc₂
            exact ⟨m, Nat.lt_succ_self m, hrest⟩
          · have hrC₂ : r ∈ C₂ := hC₂cl q hqC₂ r (Finset.mem_erase.mpr ⟨hrc₂, hrS⟩) hqr
            obtain ⟨m', hm', hw'⟩ := ih r hrC₂ hrest
            exact ⟨m', Nat.lt_trans hm' (Nat.lt_succ_self m), hw'⟩
    -- (4) Every z ∈ S \ (C₁ ∪ C₂) reaches c₁ inside M!
    have hmid_to_c₁ : ∀ z ∈ S, z ∉ C₁ → z ∉ C₂ → ReachOn G M z c₁ := by
      intro z hzS hz1 hz2
      obtain ⟨k, hw⟩ := reachOn_to_walkLenOn hzS (hSconn z hzS c₁ hc₁S)
      have hstrong : ∀ (k : ℕ) (w : V), w ∈ S → w ∉ C₁ → w ∉ C₂ →
          WalkLenOn G S k w c₁ → ReachOn G M w c₁ := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro w hwS hw1 hw2 hwk
          by_cases hwc₁ : w = c₁
          · subst hwc₁; exact .refl
          · cases hwk with
            | zero => exact (hwc₁ rfl).elim
            | @succ k' _ r _ _ hrS hwr hrest =>
              have hrNotC₁ : r ∉ C₁ := fun hrC₁ =>
                hw1 (hC₁cl r hrC₁ w (Finset.mem_erase.mpr ⟨hwc₁, hwS⟩) (G.symm.symm _ _ hwr))
              by_cases hrC₂ : r ∈ C₂
              · -- Since w ∉ C₂ and G.Adj w r with r ∈ C₂, w MUST equal c₂!
                have hwc₂ : w = c₂ := by
                  by_contra hne
                  exact hw2 (hC₂cl r hrC₂ w (Finset.mem_erase.mpr ⟨hne, hwS⟩) (G.symm.symm _ _ hwr))
                obtain ⟨m', hm', hw'⟩ := hexit_C₂ k' r hrC₂ hrest
                rw [hwc₂]
                exact ih m' (Nat.lt_trans hm' (Nat.lt_succ_self k')) c₂ hc₂S hc₂_not_C₁
                  (fun h => (Finset.mem_erase.mp (hC₂sub h)).1 rfl) hw'
              · have hwM : w ∈ M := Finset.mem_erase.mpr
                  ⟨fun h => hw2 (h ▸ hvC₂),
                   Finset.mem_erase.mpr ⟨fun h => hw1 (h ▸ huC₁), hwS⟩⟩
                have hrM : r ∈ M := Finset.mem_erase.mpr
                  ⟨fun h => hrC₂ (h ▸ hvC₂),
                   Finset.mem_erase.mpr ⟨fun h => hrNotC₁ (h ▸ huC₁), hrS⟩⟩
                exact Relation.ReflTransGen.head ⟨hwM, hrM, hwr⟩
                  (ih k' (Nat.lt_succ_self k') r hrS hrNotC₁ hrC₂ hrest)
      exact hstrong k z hzS hz1 hz2 hw
    -- (5) Every vertex in M reaches c₁ inside M!
    have hM_to_c₁ : ∀ z ∈ M, ReachOn G M z c₁ := by
      intro z hzM
      have hzv : z ≠ v := (Finset.mem_erase.mp hzM).1
      have hzu : z ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hzM).2).1
      have hzS : z ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hzM).2).2
      by_cases hzC₁ : z ∈ C₁
      · exact hC₁_to_c₁ z (Finset.mem_erase.mpr ⟨hzu, hzC₁⟩)
      · by_cases hzC₂ : z ∈ C₂
        · exact (hC₂_to_c₂ z (Finset.mem_erase.mpr ⟨hzv, hzC₂⟩)).trans
            (hmid_to_c₁ c₂ hc₂S hc₂_not_C₁ (fun h => (Finset.mem_erase.mp (hC₂sub h)).1 rfl))
        · exact hmid_to_c₁ z hzS hzC₁ hzC₂
    -- (6) x₀ has a 3rd neighbor z₀ ∈ M (since deg G x₀ = Δ ≥ 3 > |{u, v}|)!
    have hex_z₀ : ∃ z₀ ∈ M, G.Adj x₀ z₀ := by
      let N : Finset V := Finset.univ.filter fun w => G.Adj x₀ w
      have hNcard : N.card = Δ := hreg x₀
      have hpair : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
      have hlt : ({u, v} : Finset V).card < N.card := by omega
      obtain ⟨z₀, hz₀N, hz₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hx₀z₀ : G.Adj x₀ z₀ := (Finset.mem_filter.mp hz₀N).2
      have hz₀u : z₀ ≠ u := fun h => hz₀_not (by rw [h]; simp)
      have hz₀v : z₀ ≠ v := fun h => hz₀_not (by rw [h]; simp)
      have hz₀x₀ : z₀ ≠ x₀ := (G.ne_of_adj hx₀z₀).symm
      exact ⟨z₀, Finset.mem_erase.mpr ⟨hz₀v, Finset.mem_erase.mpr ⟨hz₀u,
        Finset.mem_erase.mpr ⟨hz₀x₀, Finset.mem_univ z₀⟩⟩⟩, hx₀z₀⟩
    obtain ⟨z₀, hz₀M, hx₀z₀⟩ := hex_z₀
    -- (7) Every vertex in T = (univ.erase u).erase v reaches c₁ inside T!
    have hT_to_c₁ : ∀ z ∈ T, ReachOn G T z c₁ := by
      intro z hzT
      by_cases hzx₀ : z = x₀
      · subst hzx₀
        have hz₀T : z₀ ∈ T := hMsubT hz₀M
        have hz₀_c₁ : ReachOn G T z₀ c₁ :=
          (hM_to_c₁ z₀ hz₀M).head_induction_on .refl fun hab _ ih =>
            Relation.ReflTransGen.head ⟨hMsubT hab.1, hMsubT hab.2.1, hab.2.2⟩ ih
        exact Relation.ReflTransGen.head ⟨hzT, hz₀T, hx₀z₀⟩ hz₀_c₁
      · have hzM : z ∈ M := by
          have h1 := Finset.mem_erase.mp hzT
          have h2 := Finset.mem_erase.mp h1.2
          exact Finset.mem_erase.mpr ⟨h1.1, Finset.mem_erase.mpr ⟨h2.1,
            Finset.mem_erase.mpr ⟨hzx₀, Finset.mem_univ z⟩⟩⟩
        exact (hM_to_c₁ z hzM).head_induction_on .refl fun hab _ ih =>
          Relation.ReflTransGen.head ⟨hMsubT hab.1, hMsubT hab.2.1, hab.2.2⟩ ih
    have hTconn : IsConnectedOn G T := fun a ha b hb =>
      (hT_to_c₁ a ha).trans (reachOn_symm (hT_to_c₁ b hb))
    exact ⟨u, v, x₀, huv, hx₀u, hx₀v, hnuv, hTconn⟩

/-- **Brooks' Graph Coloring Theorem (1941)** (proved 100% from scratch):
    Every connected finite simple graph `G` with maximum degree `≤ Δ` (`Δ ≥ 3`) that is NOT
    complete (`∃ a b, a ≠ b ∧ ¬ G.Adj a b`) admits a proper `Δ`-vertex-coloring. -/
theorem brooks_theorem {Δ : ℕ} (hΔ : 3 ≤ Δ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : IsConnectedOn G Finset.univ)
    (hdeg : ∀ v : V, deg G v ≤ Δ)
    (hnot_complete : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b) :
    ∃ col : V → Fin Δ, IsProper G Δ col := by
  have hΔ1 : 1 ≤ Δ := by omega
  by_cases hreg : ∀ v : V, deg G v = Δ
  · by_cases h2conn : ∀ x : V, IsConnectedOn G (Finset.univ.erase x)
    · obtain ⟨u, v, w, huv, hwu, hwv, hnadj, hconn_uv⟩ :=
        exists_cherry_of_two_connected hΔ G hconn h2conn hreg hnot_complete
      let seed : Finset V := {u, v}
      let R : Finset V := (Finset.univ.erase u).erase v
      have hwu_ne : w ≠ u := G.ne_of_adj hwu
      have hwv_ne : w ≠ v := G.ne_of_adj hwv
      have hwR : w ∈ R := Finset.mem_erase.mpr ⟨hwv_ne, Finset.mem_erase.mpr ⟨hwu_ne, Finset.mem_univ w⟩⟩
      have hdisj : Disjoint seed R := by
        rw [Finset.disjoint_left]
        intro z hz hzR
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hzR).2).1 rfl
        · rw [Finset.mem_singleton.mp hz'] at hzR
          exact (Finset.mem_erase.mp hzR).1 rfl
      let c0 : Fin Δ := ⟨0, hΔ1⟩
      have hprop_seed : IsProperOn G seed Δ (fun _ => c0) := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with hau | ha' <;>
        rcases Finset.mem_insert.mp hb with hbu | hb'
        · subst hau; subst hbu; exact (G.loopless.irrefl _ hab).elim
        · subst hau; rw [Finset.mem_singleton.mp hb'] at hab; exact (hnadj hab).elim
        · subst hbu; rw [Finset.mem_singleton.mp ha'] at hab; exact (hnadj (G.symm.symm _ _ hab)).elim
        · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab
          exact (G.loopless.irrefl v hab).elim
      have hroot : deg G w < Δ ∨ (deg G w ≤ Δ ∧ ∃ u₁ ∈ seed, ∃ u₂ ∈ seed, u₁ ≠ u₂ ∧
          G.Adj w u₁ ∧ G.Adj w u₂ ∧ (fun _ => c0) u₁ = (fun _ => c0) u₂) :=
        Or.inr ⟨hdeg w, u, Finset.mem_insert_self u {v}, v,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self v), huv, hwu, hwv, rfl⟩
      obtain ⟨col, hprop, _⟩ := greedy_color_to_root hΔ1 G (w := w)
        R.card seed R (fun _ => c0) rfl hdisj hwR hconn_uv hprop_seed
        (fun z _ _ => hdeg z) hroot
      have hunion : seed ∪ R = Finset.univ := by
        ext z
        simp only [seed, R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
        tauto
      exact ⟨col, fun a b hab => hprop a (by rw [hunion]; exact Finset.mem_univ a)
        b (by rw [hunion]; exact Finset.mem_univ b) hab⟩
    · push Not at h2conn
      obtain ⟨x, hx⟩ := h2conn
      exact brooks_of_cut_vertex hΔ1 G hconn hdeg hx
  · push Not at hreg
    obtain ⟨w, hw⟩ := hreg
    have hw_lt : deg G w < Δ := lt_of_le_of_ne (hdeg w) hw
    exact brooks_of_not_regular hΔ1 G hconn hdeg hw_lt

end BrooksTheorem
