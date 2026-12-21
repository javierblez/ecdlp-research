import Mathlib

/-!
# Minimum Degree ≤ 5, Six-Color & Triangle-Free Four-Color Theorems, Kempe Chains, & Heawood's Five-Color Theorem (1890)

A 100%-from-scratch Lean 4 + Mathlib formalization of planar graph coloring theory:

1. **Minimum Degree Bounds** (`exists_vertex_deg_le_five`, `exists_vertex_deg_le_three_triangle_free`):
   Every nonempty Euler-planar graph (`|E| + 6 ≤ 3|V|`) has a vertex of degree `≤ 5`, and every
   nonempty triangle-free Euler-planar graph (`|E| + 4 ≤ 2|V|`) has a vertex of degree `≤ 3`.
2. **Six-Color & Triangle-Free Four-Color Theorems** (`six_color_theorem`,
   `four_color_triangle_free_theorem`): Complete inductive proofs from hereditary Euler edge bounds.
3. **Kempe-Chain Swap Theorem** (`kempeSwap_proper`): Swapping any two colors `a ↔ b` on a connected
   component of the `{a, b}`-bicolored subgraph preserves properness of any `k`-coloring.
4. **K₅-Freeness & Heawood's Five-Color Theorem (1890)** (`no_five_clique`,
   `heawood_five_color_theorem`): Every finite simple graph in any minor-closed Euler-planar class
   admits a proper `5`-coloring, proved via `K₅`-freeness and double edge contraction.
-/

namespace HeawoodFiveColor
/-! ## Section 3: Minimum Degree `≤ 5`, Six-Color Theorem, Kempe Swaps, & Heawood's Five-Color Theorem (1890) -/

section GraphColoring

/-- A finite simple graph satisfies the **Euler planar edge bound** if `|V| ≥ 3 → |E| + 6 ≤ 3|V|`. -/
def SatisfiesEulerBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  3 ≤ Fintype.card V → G.edgeFinset.card + 6 ≤ 3 * Fintype.card V

/-- Proper `k`-coloring of a simple graph `G`. -/
def IsProperColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) (c : V → Fin k) : Prop :=
  ∀ u v : V, G.Adj u v → c u ≠ c v

/-- **Minimum Degree `≤ 5` Theorem**:
    Every nonempty finite simple graph satisfying the Euler planar edge bound has a vertex of
    degree `≤ 5`. -/
theorem exists_vertex_deg_le_five {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE : SatisfiesEulerBound G) :
    ∃ v : V, G.degree v ≤ 5 := by
  by_cases hlt : Fintype.card V < 3
  · obtain ⟨v⟩ := ‹Nonempty V›
    refine ⟨v, ?_⟩
    have hle : G.degree v < Fintype.card V := G.degree_lt_card_verts v
    omega
  · push Not at hlt
    have hbd := hE hlt
    have hhand : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    by_contra hall
    push Not at hall
    have hge6 : 6 * Fintype.card V ≤ ∑ v : V, G.degree v := by
      calc 6 * Fintype.card V = ∑ _v : V, 6 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]; ring
        _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ => hall v
    omega

/-- A finite simple graph satisfies the **triangle-free Euler planar bound** if `|V| ≥ 3 → |E| + 4 ≤ 2|V|`. -/
def SatisfiesTriangleFreeEulerBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  3 ≤ Fintype.card V → G.edgeFinset.card + 4 ≤ 2 * Fintype.card V

/-- **Minimum Degree `≤ 3` Theorem (Triangle-Free Planar Graphs)**:
    Every nonempty finite simple graph satisfying `|V| ≥ 3 → |E| + 4 ≤ 2|V|` has a vertex of
    degree `≤ 3`. -/
theorem exists_vertex_deg_le_three_triangle_free {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE : SatisfiesTriangleFreeEulerBound G) :
    ∃ v : V, G.degree v ≤ 3 := by
  by_cases hlt : Fintype.card V < 3
  · obtain ⟨v⟩ := ‹Nonempty V›
    refine ⟨v, ?_⟩
    have hle : G.degree v < Fintype.card V := G.degree_lt_card_verts v
    omega
  · push Not at hlt
    have hbd := hE hlt
    have hhand : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    by_contra hall
    push Not at hall
    have hge4 : 4 * Fintype.card V ≤ ∑ v : V, G.degree v := by
      calc 4 * Fintype.card V = ∑ _v : V, 4 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]; ring
        _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ => hall v
    omega

private lemma card_subtype_finset {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Fintype.card {x : V // x ∈ (S : Set V)} = S.card := by
  rw [Fintype.card_subtype]
  congr 1; ext x; simp

/-- **General `d`-Degeneracy Coloring Theorem (Szekeres–Wilf 1968)**:
    If every nonempty induced subgraph of `G` has a vertex of degree `≤ d`, then `G` admits a
    proper `(d + 1)`-coloring. -/
theorem degenerate_coloring (d : ℕ) :
    ∀ n : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      (∀ (S : Finset V), S.Nonempty → ∃ v : {x : V // x ∈ (S : Set V)}, (G.induce (S : Set V)).degree v ≤ d) →
      ∃ c : V → Fin (d + 1), IsProperColoring G (d + 1) c := by
  intro n
  induction n with
  | zero =>
    intro V _ _ G _ hcard _
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨fun v => (hempty.false v).elim, fun u => (hempty.false u).elim⟩
  | succ k ih =>
    intro V _ _ G _ hcard hdeg
    have hne : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    obtain ⟨⟨v, _⟩, hv_deg'⟩ := hdeg Finset.univ hne
    have hv_deg : G.degree v ≤ d := by
      have hnb : (G.neighborFinset v).card = ((G.induce (Finset.univ : Finset V)).neighborFinset ⟨v, Finset.mem_univ v⟩).card := by
        refine Finset.card_bij (fun u _ => (⟨u, Finset.mem_univ u⟩ : {x : V // x ∈ (Finset.univ : Finset V)}))
          (fun u hu => ((G.induce (Finset.univ : Finset V)).mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hu))
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun u hu => by
            rw [SimpleGraph.mem_neighborFinset] at hu
            exact ⟨u.1, (G.mem_neighborFinset v u.1).mpr hu, rfl⟩)
      change (G.neighborFinset v).card ≤ d
      rw [hnb]; exact hv_deg'
    let S : Finset V := Finset.univ.erase v
    let W := {x : V // x ∈ (S : Set V)}
    let H : SimpleGraph W := G.induce (S : Set V)
    have hcardW : Fintype.card W = k := by
      change Fintype.card {x : V // x ∈ (S : Set V)} = k
      rw [card_subtype_finset S, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]; omega
    have hH_deg : ∀ (T : Finset W), T.Nonempty →
        ∃ u : {x : W // x ∈ (T : Set W)}, (H.induce (T : Set W)).degree u ≤ d := by
      intro T hT
      let S' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
      have hS'_ne : S'.Nonempty := hT.map
      obtain ⟨⟨w, hw⟩, hw_deg⟩ := hdeg S' hS'_ne
      obtain ⟨wW, hwW_T, hwW_eq⟩ := Finset.mem_map.mp hw
      dsimp only [Function.Embedding.coeFn_mk] at hwW_eq
      refine ⟨⟨wW, hwW_T⟩, ?_⟩
      have hnb : ((H.induce (T : Set W)).neighborFinset ⟨wW, hwW_T⟩).card =
          ((G.induce (S' : Set V)).neighborFinset ⟨w, hw⟩).card := by
        refine Finset.card_bij
          (fun u _ => (⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩ : {x : V // x ∈ (S' : Set V)}))
          (fun u hu => by
            have h1 : G.Adj wW.1 u.1.1 := ((H.induce (T : Set W)).mem_neighborFinset _ _).mp hu
            rw [hwW_eq] at h1
            exact ((G.induce (S' : Set V)).mem_neighborFinset _ _).mpr h1)
          (fun a _ b _ h => Subtype.ext (Subtype.ext (show a.1.1 = b.1.1 from
            congrArg (fun x : {x : V // x ∈ (S' : Set V)} => x.1) h)))
          (fun y hy => by
            obtain ⟨uW, huW_T, huW_eq⟩ := Finset.mem_map.mp y.2
            dsimp only [Function.Embedding.coeFn_mk] at huW_eq
            have h1 : G.Adj w y.1 := ((G.induce (S' : Set V)).mem_neighborFinset _ _).mp hy
            refine ⟨⟨uW, huW_T⟩, ((H.induce (T : Set W)).mem_neighborFinset _ _).mpr ?_, Subtype.ext huW_eq⟩
            change G.Adj wW.1 uW.1; rwa [hwW_eq, huW_eq])
      change ((H.induce (T : Set W)).neighborFinset ⟨wW, hwW_T⟩).card ≤ d
      rw [hnb]; exact hw_deg
    obtain ⟨cW, hcW⟩ := ih H hcardW hH_deg
    let used : Finset (Fin (d + 1)) :=
      (G.neighborFinset v).attach.image
        (fun ⟨u, hu⟩ => cW ⟨u, Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp hu)).symm, Finset.mem_univ u⟩⟩)
    have hused_card : used.card ≤ d := by
      calc used.card ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
        _ = (G.neighborFinset v).card := Finset.card_attach
        _ = G.degree v := rfl
        _ ≤ d := hv_deg
    have hfree : (Finset.univ \ used).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    let col : Fin (d + 1) := hfree.choose
    have hcol_free : col ∉ used := (Finset.mem_sdiff.mp hfree.choose_spec).2
    let c : V → Fin (d + 1) := fun x =>
      if h : x = v then col else cW ⟨x, Finset.mem_erase.mpr ⟨h, Finset.mem_univ x⟩⟩
    refine ⟨c, fun x y hxy => ?_⟩
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := (G.ne_of_adj hxy).symm
      simp only [c, dite_eq_left rfl, dite_eq_right hyv]
      intro heq; apply hcol_free
      exact Finset.mem_image.mpr ⟨⟨y, (G.mem_neighborFinset _ _).mpr hxy⟩, Finset.mem_attach _ _, heq.symm⟩
    · by_cases hyv : y = v
      · subst hyv
        simp only [c, dite_eq_right hxv, dite_eq_left rfl]
        intro heq; apply hcol_free
        exact Finset.mem_image.mpr ⟨⟨x, (G.mem_neighborFinset _ _).mpr hxy.symm⟩, Finset.mem_attach _ _, heq⟩
      · simp only [c, dite_eq_right hxv, dite_eq_right hyv]
        exact hcW ⟨x, Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩⟩
          ⟨y, Finset.mem_erase.mpr ⟨hyv, Finset.mem_univ y⟩⟩ hxy

/-- **Six-Color Theorem (100% from scratch)**:
    Every finite simple graph whose induced subgraphs satisfy the Euler planar edge bound admits
    a proper `6`-coloring. -/
theorem six_color_theorem {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hhered : ∀ (S : Finset V), SatisfiesEulerBound (G.induce (S : Set V))) :
    ∃ c : V → Fin 6, IsProperColoring G 6 c :=
  degenerate_coloring 5 (Fintype.card V) G rfl fun S hS => by
    have : Nonempty {x : V // x ∈ (S : Set V)} := ⟨⟨hS.choose, hS.choose_spec⟩⟩
    exact exists_vertex_deg_le_five (G.induce (S : Set V)) (hhered S)

/-- **Triangle-Free Planar Four-Color Theorem (100% from scratch)**:
    Every finite simple graph whose induced subgraphs satisfy the triangle-free Euler planar bound
    (`|V| ≥ 3 → |E| + 4 ≤ 2|V|`) admits a proper `4`-coloring. -/
theorem four_color_triangle_free_theorem {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hhered : ∀ (S : Finset V), SatisfiesTriangleFreeEulerBound (G.induce (S : Set V))) :
    ∃ c : V → Fin 4, IsProperColoring G 4 c :=
  degenerate_coloring 3 (Fintype.card V) G rfl fun S hS => by
    have : Nonempty {x : V // x ∈ (S : Set V)} := ⟨⟨hS.choose, hS.choose_spec⟩⟩
    exact exists_vertex_deg_le_three_triangle_free (G.induce (S : Set V)) (hhered S)

/-- **Kempe-Chain Swap Theorem (100% from scratch)**:
    Given ANY proper `k`-coloring `c` of a simple graph `G`, distinct colors `a ≠ b`, and a
    starting vertex `s`, swapping colors `a ↔ b` on the connected component of `s` in the
    `{a, b}`-bicolored induced subgraph preserves properness of the `k`-coloring! -/
theorem kempeSwap_proper {V : Type*} (G : SimpleGraph V) {k : ℕ} {c : V → Fin k}
    (hc : IsProperColoring G k c) {a b : Fin k} (hab : a ≠ b) (s : V) :
    let H : SimpleGraph V :=
      { Adj := fun u v => G.Adj u v ∧ (c u = a ∨ c u = b) ∧ (c v = a ∨ c v = b)
        symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
        loopless := ⟨fun _ ⟨h, _, _⟩ => G.ne_of_adj h rfl⟩ }
    let inChain : V → Prop := fun v => H.Reachable s v
    let c' : V → Fin k := fun v =>
      if Classical.propDecidable (inChain v) |>.decide then
        if c v = a then b else if c v = b then a else c v
      else c v
    IsProperColoring G k c' := by
  classical
  intro H inChain c' u v huv
  have hne : c u ≠ c v := hc u v huv
  have hdec : ∀ w : V, (Classical.propDecidable (inChain w)).decide = true ↔ inChain w := fun w => by
    simp [decide_eq_true_eq]
  by_cases hu : inChain u <;> by_cases hv : inChain v
  · -- Both `u` and `v` are in the Kempe chain: swap is an involution on `Fin k`!
    simp only [c', (hdec u).mpr hu, (hdec v).mpr hv, ↓reduceIte]
    have hsw : ∀ x : Fin k, (if (if x = a then b else if x = b then a else x) = a then b
        else if (if x = a then b else if x = b then a else x) = b then a
        else if x = a then b else if x = b then a else x) = x := fun x => by
      by_cases hxa : x = a
      · subst hxa; simp [hab.symm]
      · by_cases hxb : x = b
        · subst hxb; simp
        · simp [hxa, hxb]
    intro heq
    apply hne
    rw [← hsw (c u), ← hsw (c v), heq]
  · -- `u` is in the Kempe chain, `v` is NOT: could `c' u = c' v`?
    simp only [c', (hdec u).mpr hu, ↓reduceIte]
    have hvf : (Classical.propDecidable (inChain v)).decide = false := by
      cases h : (Classical.propDecidable (inChain v)).decide
      · rfl
      · exact (hv ((hdec v).mp h)).elim
    simp only [hvf, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hua hub
    · intro hvb
      have hadjH : H.Adj u v := ⟨huv, Or.inl hua, Or.inr hvb.symm⟩
      exact hv (hu.trans hadjH.reachable)
    · intro hva
      have hadjH : H.Adj u v := ⟨huv, Or.inr hub, Or.inl hva.symm⟩
      exact hv (hu.trans hadjH.reachable)
    · exact hne
  · -- `v` is in the Kempe chain, `u` is NOT: symmetric!
    have huf : (Classical.propDecidable (inChain u)).decide = false := by
      cases h : (Classical.propDecidable (inChain u)).decide
      · rfl
      · exact (hu ((hdec u).mp h)).elim
    simp only [c', huf, Bool.false_eq_true, (hdec v).mpr hv, ↓reduceIte]
    split_ifs with hva hvb
    · intro hub
      have hadjH : H.Adj v u := ⟨huv.symm, Or.inl hva, Or.inr hub⟩
      exact hu (hv.trans hadjH.reachable)
    · intro hua
      have hadjH : H.Adj v u := ⟨huv.symm, Or.inr hvb, Or.inl hua⟩
      exact hu (hv.trans hadjH.reachable)
    · exact hne
  · -- Neither `u` nor `v` is in the Kempe chain: colors unchanged!
    have huf : (Classical.propDecidable (inChain u)).decide = false := by
      cases h : (Classical.propDecidable (inChain u)).decide
      · rfl
      · exact (hu ((hdec u).mp h)).elim
    have hvf : (Classical.propDecidable (inChain v)).decide = false := by
      cases h : (Classical.propDecidable (inChain v)).decide
      · rfl
      · exact (hv ((hdec v).mp h)).elim
    simp only [c', huf, hvf, Bool.false_eq_true, ↓reduceIte]
    exact hne

/-- Elementary edge contraction identifying two distinct adjacent vertices `x, y` (`y` merged into `x`)
    on the quotient vertex set `{w : V // w ≠ y}`. -/
def contractEdge {V : Type*} [DecidableEq V] (G : SimpleGraph V) (x y : V) :
    SimpleGraph {w : V // w ≠ y} where
  Adj a b :=
    a ≠ b ∧
    (G.Adj a.1 b.1 ∨ (a.1 = x ∧ G.Adj y b.1) ∨ (b.1 = x ∧ G.Adj y a.1))
  symm := ⟨fun a b ⟨hne, h⟩ =>
    ⟨hne.symm, by
      rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h1.symm
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Abstract minor-closed Euler-planar graph class: closed under induced subgraphs and edge
    contractions, with every member satisfying the Euler planar edge bound (`|V| ≥ 3 → |E| + 6 ≤ 3|V|`). -/
structure MinorClosedEulerClass where
  mem : ∀ {V : Type} [Fintype V] [DecidableEq V], SimpleGraph V → Prop
  euler : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    mem G → SatisfiesEulerBound G
  induce_closed : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V),
    mem G → mem (G.induce (S : Set V))
  contract_closed : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x y : V),
    G.Adj x y → mem G → mem (contractEdge G x y)

/-- No graph in a `MinorClosedEulerClass` can contain a `5`-clique (`K₅`-freeness). -/
theorem no_five_clique (P : MinorClosedEulerClass)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : P.mem G) (S : Finset V) (hS5 : S.card = 5)
    (hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) : False := by
  have hS_mem := P.induce_closed G S hG
  have hbd := P.euler (G.induce (S : Set V)) hS_mem
  have hcard : Fintype.card (S : Set V) = 5 := by
    rw [← hS5]
    convert card_subtype_finset S
  have h1 := hbd (by rw [hcard]; omega)
  rw [hcard] at h1
  -- Every vertex in the 5-clique has degree 4, so `2 * |E| = 5 * 4 = 20`, hence `|E| = 10`!
  have hdeg4 : ∀ x : (S : Set V), (G.induce (S : Set V)).degree x = 4 := by
    intro x
    have hnb : (G.induce (S : Set V)).neighborFinset x = Finset.univ.erase x := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · exact fun h => (SimpleGraph.ne_of_adj _ h).symm
      · intro hne
        exact hclique x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h).symm)
    change ((G.induce (S : Set V)).neighborFinset x).card = 4
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]
  have hhand := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
  simp_rw [hdeg4] at hhand
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, hcard] at hhand
  omega

/-- **Heawood's Five-Color Theorem (1890) (100% from scratch)**:
    Every finite simple graph `G` in any minor-closed Euler-planar class `P` admits a proper
    `5`-coloring `c : V → Fin 5`. -/
theorem heawood_five_color_theorem (P : MinorClosedEulerClass) :
    ∀ n : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → P.mem G →
      ∃ c : V → Fin 5, IsProperColoring G 5 c := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G _ hcard hG
    by_cases h0 : n = 0
    · subst h0
      have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
      exact ⟨fun v => (hempty.false v).elim, fun u => (hempty.false u).elim⟩
    · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v, hv_deg⟩ := exists_vertex_deg_le_five G (P.euler G hG)
      by_cases hle4 : G.degree v ≤ 4
      · -- Case 1: `deg v ≤ 4` — delete `v`, 5-color `G - v`, assign a free color to `v`!
        let S : Finset V := Finset.univ.erase v
        have hcardS : Fintype.card {x : V // x ∈ (S : Set V)} = n - 1 := by
          rw [card_subtype_finset S, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
        obtain ⟨cS, hcS⟩ := ih (n - 1) (by omega) (G.induce (S : Set V)) hcardS (P.induce_closed G S hG)
        let used : Finset (Fin 5) :=
          (G.neighborFinset v).attach.image
            (fun ⟨u, hu⟩ => cS ⟨u, Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp hu)).symm, Finset.mem_univ u⟩⟩)
        have hused_le : used.card ≤ 4 := by
          calc used.card ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
            _ = G.degree v := Finset.card_attach
            _ ≤ 4 := hle4
        have hfree : (Finset.univ \ used).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          omega
        let col : Fin 5 := hfree.choose
        have hcol_free : col ∉ used := (Finset.mem_sdiff.mp hfree.choose_spec).2
        let c : V → Fin 5 := fun x =>
          if h : x = v then col else cS ⟨x, Finset.mem_erase.mpr ⟨h, Finset.mem_univ x⟩⟩
        refine ⟨c, fun x y hxy => ?_⟩
        by_cases hxv : x = v
        · subst hxv
          have hyv : y ≠ x := (G.ne_of_adj hxy).symm
          simp only [c, dite_eq_left rfl, dite_eq_right hyv]
          intro heq; apply hcol_free
          exact Finset.mem_image.mpr ⟨⟨y, (G.mem_neighborFinset _ _).mpr hxy⟩, Finset.mem_attach _ _, heq.symm⟩
        · by_cases hyv : y = v
          · subst hyv
            simp only [c, dite_eq_right hxv, dite_eq_left rfl]
            intro heq; apply hcol_free
            exact Finset.mem_image.mpr ⟨⟨x, (G.mem_neighborFinset _ _).mpr hxy.symm⟩, Finset.mem_attach _ _, heq⟩
          · simp only [c, dite_eq_right hxv, dite_eq_right hyv]
            exact hcS ⟨x, Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩⟩
              ⟨y, Finset.mem_erase.mpr ⟨hyv, Finset.mem_univ y⟩⟩ hxy
      · -- Case 2: `deg v = 5` — by `no_five_clique`, `N(v)` has two non-adjacent vertices `u₁, u₂`!
        have hdeg5 : (G.neighborFinset v).card = 5 := by change G.degree v = 5; omega
        have hnonadj : ∃ u₁ ∈ G.neighborFinset v, ∃ u₂ ∈ G.neighborFinset v, u₁ ≠ u₂ ∧ ¬ G.Adj u₁ u₂ := by
          by_contra hall
          push Not at hall
          exact no_five_clique P G hG (G.neighborFinset v) hdeg5 hall
        obtain ⟨u₁, hu₁, u₂, hu₂, hu12, hnot_adj⟩ := hnonadj
        have hv_u1 : G.Adj v u₁ := (G.mem_neighborFinset _ _).mp hu₁
        have hv_u2 : G.Adj v u₂ := (G.mem_neighborFinset _ _).mp hu₂
        have hu1_ne_v : u₁ ≠ v := (G.ne_of_adj hv_u1).symm
        have hu2_ne_v : u₂ ≠ v := (G.ne_of_adj hv_u2).symm
        -- Step 2a: Contract edge `(u₁, v)` (deleting `v`, merging `v` into `u₁`) -> `G₁` on `{w // w ≠ v}`!
        let G₁ := contractEdge G u₁ v
        have hG₁_mem : P.mem G₁ := P.contract_closed G u₁ v hv_u1.symm hG
        let u₁' : {w : V // w ≠ v} := ⟨u₁, hu1_ne_v⟩
        let u₂' : {w : V // w ≠ v} := ⟨u₂, hu2_ne_v⟩
        have hadj_12 : G₁.Adj u₂' u₁' :=
          ⟨fun h => hu12 (congrArg Subtype.val h).symm, Or.inr (Or.inr ⟨rfl, hv_u2⟩)⟩
        -- Step 2b: Contract edge `(u₂', u₁')` (deleting `u₁'`, merging `u₁'` into `u₂'`) -> `G₂` on `W₂`!
        let G₂ := contractEdge G₁ u₂' u₁'
        have hG₂_mem : P.mem G₂ := P.contract_closed G₁ u₂' u₁' hadj_12 hG₁_mem
        have hcard1 : Fintype.card {w : V // w ≠ v} = n - 1 := by
          rw [Fintype.card_subtype]
          have hfilt : Finset.univ.filter (fun w : V => w ≠ v) = Finset.univ.erase v := by ext w; simp
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
        have hcard2 : Fintype.card {w : {w : V // w ≠ v} // w ≠ u₁'} = n - 2 := by
          rw [Fintype.card_subtype]
          have hfilt : Finset.univ.filter (fun w : {w : V // w ≠ v} => w ≠ u₁') = Finset.univ.erase u₁' := by
            ext w; simp
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ u₁'), Finset.card_univ, hcard1]; omega
        have hn2 : 2 ≤ n := by
          have hlt : G.degree v < n := hcard ▸ G.degree_lt_card_verts v
          omega
        classical
        obtain ⟨c₂, hc₂⟩ := ih (n - 2) (by omega) G₂ hcard2 hG₂_mem
        -- Lift `c₂` to `G - v`, assigning BOTH `u₁` and `u₂` the color `c₂ ⟨u₂', _⟩`!
        have hu2'_ne : u₂' ≠ u₁' := fun h => hu12 (congrArg Subtype.val h).symm
        let col12 : Fin 5 := c₂ ⟨u₂', hu2'_ne⟩
        let c₀ : {w : V // w ≠ v} → Fin 5 := fun w =>
          if h : w = u₁' then col12 else c₂ ⟨w, h⟩
        -- Verify `c₀` is a proper 5-coloring of `G - v`!
        have hc₀_proper : ∀ (a b : {w : V // w ≠ v}), G.Adj a.1 b.1 → c₀ a ≠ c₀ b := by
          intro a b hab
          have hab_ne : a ≠ b := fun h => G.ne_of_adj (h ▸ hab) rfl
          by_cases ha1 : a = u₁'
          · subst ha1
            have hb1 : b ≠ u₁' := hab_ne.symm
            have hb2 : b ≠ u₂' := fun h => by
              subst h; exact hnot_adj hab
            simp only [c₀, dite_eq_left rfl, dite_eq_right hb1]
            -- `b` is adjacent to `u₁` in `G`, hence adjacent to `u₁'` in `G₁`, hence adjacent to `u₂'` in `G₂`!
            have hG1 : G₁.Adj u₁' b := ⟨hb1.symm, Or.inl hab⟩
            have hG2 : G₂.Adj ⟨u₂', hu2'_ne⟩ ⟨b, hb1⟩ :=
              ⟨fun h => hb2 (congrArg Subtype.val h).symm, Or.inr (Or.inl ⟨rfl, hG1⟩)⟩
            exact hc₂ ⟨u₂', hu2'_ne⟩ ⟨b, hb1⟩ hG2
          · by_cases hb1 : b = u₁'
            · subst hb1
              have ha2 : a ≠ u₂' := fun h => by
                subst h; exact hnot_adj hab.symm
              simp only [c₀, dite_eq_right ha1, dite_eq_left rfl]
              have hG1 : G₁.Adj u₁' a := ⟨Ne.symm ha1, Or.inl hab.symm⟩
              have hG2 : G₂.Adj ⟨a, ha1⟩ ⟨u₂', hu2'_ne⟩ :=
                ⟨fun h => ha2 (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, hG1⟩)⟩
              exact hc₂ ⟨a, ha1⟩ ⟨u₂', hu2'_ne⟩ hG2
            · simp only [c₀, dite_eq_right ha1, dite_eq_right hb1]
              have hG1 : G₁.Adj a b := ⟨hab_ne, Or.inl hab⟩
              have hG2 : G₂.Adj ⟨a, ha1⟩ ⟨b, hb1⟩ :=
                ⟨fun h => hab_ne (congrArg Subtype.val h), Or.inl hG1⟩
              exact hc₂ ⟨a, ha1⟩ ⟨b, hb1⟩ hG2
        -- The 5 neighbors of `v` use AT MOST 4 colors under `c₀` because `c₀ u₁' = c₀ u₂' = col12`!
        let used : Finset (Fin 5) :=
          (G.neighborFinset v).attach.image
            (fun ⟨u, hu⟩ => c₀ ⟨u, (G.ne_of_adj ((G.mem_neighborFinset _ _).mp hu)).symm⟩)
        have hused_sub : used ⊆ ((G.neighborFinset v).erase u₁).attach.image
            (fun ⟨u, hu⟩ => c₀ ⟨u, (G.ne_of_adj ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hu))).symm⟩) := by
          intro col hcol
          obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp hcol
          by_cases hu_eq : u = u₁
          · subst hu_eq
            refine Finset.mem_image.mpr ⟨⟨u₂, Finset.mem_erase.mpr ⟨hu12.symm, hu₂⟩⟩, Finset.mem_attach _ _, ?_⟩
            dsimp only [c₀, col12]
            rw [dite_eq_right hu2'_ne, dite_eq_left rfl]
          · exact Finset.mem_image.mpr ⟨⟨u, Finset.mem_erase.mpr ⟨hu_eq, hu⟩⟩, Finset.mem_attach _ _, rfl⟩
        have hused_le : used.card ≤ 4 := by
          calc used.card
              ≤ (((G.neighborFinset v).erase u₁).attach.image _).card := Finset.card_le_card hused_sub
            _ ≤ ((G.neighborFinset v).erase u₁).attach.card := Finset.card_image_le
            _ = ((G.neighborFinset v).erase u₁).card := Finset.card_attach
            _ = 4 := by rw [Finset.card_erase_of_mem hu₁, hdeg5]
        have hfree : (Finset.univ \ used).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          omega
        let colv : Fin 5 := hfree.choose
        have hcolv_free : colv ∉ used := (Finset.mem_sdiff.mp hfree.choose_spec).2
        let c : V → Fin 5 := fun x => if h : x = v then colv else c₀ ⟨x, h⟩
        refine ⟨c, fun x y hxy => ?_⟩
        by_cases hxv : x = v
        · subst hxv
          have hyv : y ≠ x := (G.ne_of_adj hxy).symm
          simp only [c, dite_eq_left rfl, dite_eq_right hyv]
          intro heq; apply hcolv_free
          exact Finset.mem_image.mpr ⟨⟨y, (G.mem_neighborFinset _ _).mpr hxy⟩, Finset.mem_attach _ _, heq.symm⟩
        · by_cases hyv : y = v
          · subst hyv
            simp only [c, dite_eq_right hxv, dite_eq_left rfl]
            intro heq; apply hcolv_free
            exact Finset.mem_image.mpr ⟨⟨x, (G.mem_neighborFinset _ _).mpr hxy.symm⟩, Finset.mem_attach _ _, heq⟩
          · simp only [c, dite_eq_right hxv, dite_eq_right hyv]
            exact hc₀_proper ⟨x, hxv⟩ ⟨y, hyv⟩ hxy

end GraphColoring

end HeawoodFiveColor
