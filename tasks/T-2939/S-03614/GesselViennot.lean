import Mathlib

/-!
# Lindstrom-Gessel-Viennot Lemma (1973/1985)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `DagGraph`: Finite weighted directed acyclic graph (`V` finite with linear order, strict
   topological `rank : V → ℕ` satisfying `adj u v → rank u < rank v`, edge weights `w : V → V → R`
   in any commutative ring `R`).
2. `allPaths`: Finite set of all directed paths from `a` to `b` (exact completeness via strict rank
   bound), with multiplicative path weight `pathWeight w p`.
3. `splitPathAt` & `swapPathTails`: Splitting a strictly rank-increasing DAG path at any visited
   vertex `v` into `(prefix, suffix)` and swapping tails of two intersecting paths `(P_i, P_j)` at
   `v` — preserving the EXACT multiset of visited vertices, preserving the product of path weights,
   and reversing the permutation sign `Equiv.Perm.sign (σ * swap i j) = - Equiv.Perm.sign σ`.
4. `lindstrom_gessel_viennot`: **Lindstrom-Gessel-Viennot Lemma (1973/1985)** — for any source
   tuple `A : Fin n → V` and sink tuple `B : Fin n → V`, the determinant of the path-weight matrix
   `M i j = ∑ p ∈ allPaths G (A i) (B j), pathWeight G.w p` equals the signed sum over ONLY
   **pairwise vertex-disjoint** path systems:
   `Matrix.det M = ∑ s ∈ vertexDisjointSystems G A B, (s.1.sign : R) * systemWeight G.w s`.
-/

namespace GesselViennot

open Finset Matrix

/-- Finite weighted DAG on a finite linearly ordered vertex type `V` with strict topological rank. -/
structure DagGraph (V : Type*) (R : Type*) [CommRing R] where
  rank : V → ℕ
  adj : V → V → Prop
  hacyc : ∀ u v : V, adj u v → rank u < rank v
  w : V → V → R

/-- Predicate that a list `p : List V` is a valid directed path in `G` from `a` to `b`. -/
inductive IsDagPath {V R : Type*} [CommRing R] (G : DagGraph V R) : V → V → List V → Prop
  | single (a : V) : IsDagPath G a a [a]
  | cons {a c b : V} {rest : List V} :
      G.adj a c → IsDagPath G c b (c :: rest) → IsDagPath G a b (a :: c :: rest)

/-- Multiplicative edge-weight product along a vertex list `p : List V`. -/
def pathWeight {V R : Type*} [CommRing R] (w : V → V → R) : List V → R
  | [] => 1
  | [_] => 1
  | u :: v :: rest => w u v * pathWeight w (v :: rest)

private lemma isDagPath_head_mem {V R : Type*} [CommRing R] {G : DagGraph V R}
    {a b : V} {p : List V} (hp : IsDagPath G a b p) : a ∈ p ∧ b ∈ p := by
  induction hp with
  | single a => exact ⟨by simp, by simp⟩
  | cons _ _ ih => exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ ih.2⟩

private lemma isDagPath_rank_strict {V R : Type*} [CommRing R] {G : DagGraph V R}
    {a b : V} {p : List V} (hp : IsDagPath G a b p) :
    p.Pairwise fun x y => G.rank x < G.rank y := by
  induction hp with
  | single a => simp
  | @cons a c b rest hac hrest ih =>
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih⟩
    rcases List.mem_cons.mp hy with hyc | hy'
    · rw [hyc]; exact G.hacyc a c hac
    · have hcy : G.rank c < G.rank y := (List.pairwise_cons.mp ih).1 y hy'
      exact lt_trans (G.hacyc a c hac) hcy

private lemma isDagPath_nodup {V R : Type*} [CommRing R] {G : DagGraph V R}
    {a b : V} {p : List V} (hp : IsDagPath G a b p) : p.Nodup :=
  (isDagPath_rank_strict hp).imp fun h heq => by rw [heq] at h; exact lt_irrefl _ h

private lemma isDagPath_length_le {V R : Type*} [CommRing R] {G : DagGraph V R}
    {a b : V} {p : List V} (hp : IsDagPath G a b p) :
    p.length ≤ G.rank b - G.rank a + 1 ∧ G.rank a ≤ G.rank b := by
  induction hp with
  | single a => simp
  | @cons a c b rest hac _ ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hlt := G.hacyc a c hac
    simp only [List.length_cons] at ih1 ⊢
    exact ⟨by omega, by omega⟩

/-- Finite enumeration of all DAG paths from `a` to `b` bounded by fuel `k` (complete for `k = G.rank b - G.rank a`). -/
noncomputable def pathsWithFuel {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : DagGraph V R) : ℕ → V → V → Finset (List V)
  | 0, a, b => if a = b then {[a]} else ∅
  | k + 1, a, b =>
      open Classical in
      (if a = b then {[a]} else ∅) ∪
        ((Finset.univ.filter fun c => G.adj a c).biUnion fun c =>
          (pathsWithFuel G k c b).image fun p => a :: p)

private lemma mem_pathsWithFuel {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : DagGraph V R) :
    ∀ (k : ℕ) (a b : V) (p : List V),
      p ∈ pathsWithFuel G k a b ↔ IsDagPath G a b p ∧ p.length ≤ k + 1 := by
  classical
  intro k
  induction k with
  | zero =>
    intro a b p
    simp only [pathsWithFuel]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨.single a, by simp⟩
      · rintro ⟨hp, hlen⟩
        cases hp with
        | single => rfl
        | cons _ _ => simp at hlen
    · simp only [hab, ↓reduceIte, Finset.notMem_empty, false_iff, not_and]
      intro hp hlen
      cases hp with
      | single => exact hab rfl
      | cons _ _ => simp at hlen
  | succ k ih =>
    intro a b p
    simp only [pathsWithFuel, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro (h0 | ⟨c, hac, q, hq, rfl⟩)
      · by_cases hab : a = b
        · subst hab; simp only [↓reduceIte, Finset.mem_singleton] at h0; subst h0
          exact ⟨.single a, by simp⟩
        · simp [hab] at h0
      · obtain ⟨hq_path, hq_len⟩ := (ih c b q).mp hq
        cases hq_path with
        | single => exact ⟨.cons hac (.single _), by simp⟩
        | cons h1 h2 => exact ⟨.cons hac (.cons h1 h2), by simp at hq_len ⊢; omega⟩
    · rintro ⟨hp, hlen⟩
      cases hp with
      | single => left; simp
      | @cons _ c _ rest hac hrest =>
        right
        refine ⟨c, hac, c :: rest, (ih c b (c :: rest)).mpr ⟨hrest, by simp at hlen ⊢; omega⟩, rfl⟩

/-- Complete Finset of ALL directed DAG paths from `a` to `b`. -/
noncomputable def allPaths {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : DagGraph V R) (a b : V) : Finset (List V) :=
  pathsWithFuel G (G.rank b - G.rank a) a b

theorem mem_allPaths {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : DagGraph V R) (a b : V) (p : List V) :
    p ∈ allPaths G a b ↔ IsDagPath G a b p := by
  unfold allPaths
  rw [mem_pathsWithFuel]
  exact ⟨fun h => h.1, fun h => ⟨h, (isDagPath_length_le h).1⟩⟩

/-! ### Path Splitting at an Intermediate Vertex and Tail Swapping -/

/-- Split a DAG path `p` from `a` to `b` at any visited vertex `v ∈ p` into unique
    prefix `a → v` and suffix `v → b`! -/
private lemma split_dagPath {V R : Type*} [CommRing R] {G : DagGraph V R}
    {a b v : V} {p : List V} (hp : IsDagPath G a b p) (hv : v ∈ p) :
    ∃ (pre suf : List V),
      p = pre ++ v :: suf ∧
      IsDagPath G a v (pre ++ [v]) ∧
      IsDagPath G v b (v :: suf) ∧
      pathWeight G.w p = pathWeight G.w (pre ++ [v]) * pathWeight G.w (v :: suf) := by
  induction hp with
  | single a =>
    have hva : v = a := List.mem_singleton.mp hv
    subst hva
    exact ⟨[], [], rfl, .single v, .single v, by simp [pathWeight]⟩
  | @cons a c b rest hac hrest ih =>
    rcases List.mem_cons.mp hv with hva | hv'
    · subst v
      exact ⟨[], c :: rest, rfl, .single a, .cons hac hrest, by simp [pathWeight]⟩
    · obtain ⟨pre, suf, hpeq, hpre, hsuf, hwt⟩ := ih hv'
      have hpre_cons : IsDagPath G a v (a :: pre ++ [v]) := by
        cases pre with
        | nil =>
          simp only [List.nil_append] at hpeq hpre ⊢
          have hcv : c = v := List.cons.inj hpeq |>.1
          subst hcv
          exact .cons hac (.single c)
        | cons x xs =>
          simp only [List.cons_append] at hpeq hpre ⊢
          have hcx : c = x := List.cons.inj hpeq |>.1
          subst hcx
          exact .cons hac hpre
      have hwt_cons : pathWeight G.w (a :: c :: rest) =
          pathWeight G.w ((a :: pre) ++ [v]) * pathWeight G.w (v :: suf) := by
        have h1 : pathWeight G.w (a :: c :: rest) = G.w a c * pathWeight G.w (c :: rest) := rfl
        rw [h1, hwt]
        cases pre with
        | nil =>
          simp only [List.nil_append] at hpeq ⊢
          have hcv : c = v := (List.cons.inj hpeq).1
          subst hcv
          simp [pathWeight]
        | cons x xs =>
          simp only [List.cons_append] at hpeq ⊢
          have hcx : c = x := (List.cons.inj hpeq).1
          subst hcx
          simp only [pathWeight, mul_assoc]
      exact ⟨a :: pre, suf, by simp [hpeq], hpre_cons, hsuf, hwt_cons⟩

/-- Concatenating `pre ++ [v]` (`a → v`) and `v :: suf` (`v → b`) gives a valid DAG path `a → b`
    with exact multiplicative weight `pathWeight (pre ++ [v]) * pathWeight (v :: suf)`! -/
private lemma join_dagPath {V R : Type*} [CommRing R] {G : DagGraph V R}
    {a v b : V} {pre suf : List V}
    (h1 : IsDagPath G a v (pre ++ [v])) (h2 : IsDagPath G v b (v :: suf)) :
    IsDagPath G a b (pre ++ v :: suf) ∧
    pathWeight G.w (pre ++ v :: suf) = pathWeight G.w (pre ++ [v]) * pathWeight G.w (v :: suf) := by
  induction pre generalizing a with
  | nil =>
    simp only [List.nil_append] at h1 ⊢
    cases h1 with
    | single => exact ⟨h2, by simp [pathWeight]⟩
  | cons x xs ih =>
    simp only [List.cons_append] at h1 ⊢
    cases xs with
    | nil =>
      simp only [List.nil_append] at h1 ⊢
      cases h1 with
      | @cons _ c _ _ hxc hcv =>
        cases hcv with
        | single =>
          exact ⟨.cons hxc h2, by simp [pathWeight]⟩
    | cons y ys =>
      simp only [List.cons_append] at h1 ⊢
      cases h1 with
      | @cons _ c _ _ hxc hrest =>
        obtain ⟨hj, hwt⟩ := ih hrest
        simp only [List.cons_append] at hwt
        exact ⟨.cons hxc hj, by dsimp only [pathWeight]; rw [hwt, mul_assoc]⟩

/-- Unique prefix/suffix split at `v` for any `Nodup` list! -/
private lemma split_unique_of_nodup {V : Type*} {p pre₁ suf₁ pre₂ suf₂ : List V} {v : V}
    (hnd : p.Nodup) (h1 : p = pre₁ ++ v :: suf₁) (h2 : p = pre₂ ++ v :: suf₂) :
    pre₁ = pre₂ ∧ suf₁ = suf₂ := by
  have heq : pre₁ ++ v :: suf₁ = pre₂ ++ v :: suf₂ := h1.symm.trans h2
  have hnd1 : (pre₁ ++ v :: suf₁).Nodup := h1 ▸ hnd
  have hv_not1 : v ∉ pre₁ := by
    rw [List.nodup_append] at hnd1
    exact fun hm => hnd1.2.2 v hm v List.mem_cons_self rfl
  have hnd2 : (pre₂ ++ v :: suf₂).Nodup := h2 ▸ hnd
  have hv_not2 : v ∉ pre₂ := by
    rw [List.nodup_append] at hnd2
    exact fun hm => hnd2.2.2 v hm v List.mem_cons_self rfl
  have haux : ∀ (l₁ l₂ : List V), v ∉ l₁ → v ∉ l₂ →
      l₁ ++ v :: suf₁ = l₂ ++ v :: suf₂ → l₁ = l₂ ∧ suf₁ = suf₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ h2' h
      cases l₂ with
      | nil => exact ⟨rfl, (List.cons.inj h).2⟩
      | cons y ys =>
        have : v = y := (List.cons.inj h).1
        exact (h2' (this ▸ List.mem_cons_self)).elim
    | cons x xs ih =>
      intro l₂ h1' h2' h
      cases l₂ with
      | nil =>
        have : x = v := (List.cons.inj h).1
        exact (h1' (this ▸ List.mem_cons_self)).elim
      | cons y ys =>
        have hxy : x = y := (List.cons.inj h).1
        have htl : xs ++ v :: suf₁ = ys ++ v :: suf₂ := (List.cons.inj h).2
        obtain ⟨hl, hs⟩ := ih ys (fun hm => h1' (List.mem_cons_of_mem x hm))
          (fun hm => h2' (List.mem_cons_of_mem y hm)) htl
        exact ⟨by rw [hxy, hl], hs⟩
  exact haux pre₁ pre₂ hv_not1 hv_not2 heq

/-- For a DAG path split `p = pre ++ v :: suf`, every `x ∈ pre` has `rank x < rank v`
    and every `y ∈ suf` has `rank v < rank y`! -/
private lemma rank_split_lt {V R : Type*} [CommRing R] {G : DagGraph V R}
    {a b v : V} {p pre suf : List V} (hp : IsDagPath G a b p) (heq : p = pre ++ v :: suf) :
    (∀ x ∈ pre, G.rank x < G.rank v) ∧ (∀ y ∈ suf, G.rank v < G.rank y) := by
  have hpw := isDagPath_rank_strict hp
  rw [heq, List.pairwise_append] at hpw
  refine ⟨fun x hx => hpw.2.2 x hx v List.mem_cons_self,
          fun y hy => (List.pairwise_cons.mp hpw.2.1).1 y hy⟩

/-! ### Path Systems, Path-Weight Matrix, and Lindstrom-Gessel-Viennot Theorem -/

/-- The path-weight matrix `M i j = ∑ p ∈ allPaths G (A i) (B j), pathWeight G.w p`. -/
noncomputable def pathMatrix {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {n : ℕ} (G : DagGraph V R) (A B : Fin n → V) : Matrix (Fin n) (Fin n) R :=
  fun i j => ∑ p ∈ allPaths G (A i) (B j), pathWeight G.w p

/-- A path system `(σ, P)` pairs `σ : Equiv.Perm (Fin n)` with a tuple of paths `P i` from `A i` to `B (σ i)`. -/
abbrev PathSystem {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {n : ℕ} (G : DagGraph V R) (A B : Fin n → V) : Type _ :=
  Σ σ : Equiv.Perm (Fin n), ∀ i : Fin n, { p : List V // p ∈ allPaths G (A i) (B (σ i)) }

/-- Total weight of a path system `∏ i, pathWeight G.w (P i)`. -/
def systemWeight {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {n : ℕ} {G : DagGraph V R} {A B : Fin n → V} (s : PathSystem G A B) : R :=
  ∏ i : Fin n, pathWeight G.w (s.2 i).1

/-- A path system is **vertex-disjoint** (non-intersecting) iff no two distinct paths share a vertex. -/
def IsVertexDisjoint {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {n : ℕ} {G : DagGraph V R} {A B : Fin n → V} (s : PathSystem G A B) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∀ v : V, v ∈ (s.2 i).1 → v ∉ (s.2 j).1

/-- Finset of all pairwise vertex-disjoint path systems from `A` to `B`. -/
noncomputable def vertexDisjointSystems {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {n : ℕ} (G : DagGraph V R) (A B : Fin n → V) : Finset (PathSystem G A B) :=
  open Classical in
  (Finset.univ : Finset (PathSystem G A B)).filter IsVertexDisjoint

/-- Expansion of `Matrix.det (pathMatrix G A B)` as a signed sum over ALL path systems! -/
private lemma det_pathMatrix_eq_sum_systems {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {n : ℕ} (G : DagGraph V R) (A B : Fin n → V) :
    Matrix.det (pathMatrix G A B) =
      ∑ s : PathSystem G A B, (Equiv.Perm.sign s.1 : R) * systemWeight s := by
  classical
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : R) * ∏ i : Fin n, pathMatrix G A B (σ i) i =
      (Equiv.Perm.sign σ⁻¹ : R) * ∏ i : Fin n, pathMatrix G A B i (σ⁻¹ i) := by
    intro σ
    rw [Equiv.Perm.sign_inv]
    congr 1
    refine Fintype.prod_equiv σ (fun i => pathMatrix G A B (σ i) i)
      (fun j => pathMatrix G A B j (σ⁻¹ j)) fun i => ?_
    simp
  -- Reindex ∑ σ by σ ↦ σ⁻¹ so matrix entry is pathMatrix G A B i (σ i)!
  have hdet_inv : Matrix.det (pathMatrix G A B) =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : R) * ∏ i : Fin n, pathMatrix G A B i (σ i) := by
    rw [Matrix.det_apply]
    have h1 : ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, pathMatrix G A B (σ i) i =
        ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ⁻¹ : R) * ∏ i : Fin n, pathMatrix G A B i (σ⁻¹ i) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      exact hterm σ
    rw [h1]
    exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun _ => rfl
  rw [hdet_inv, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only [pathMatrix, systemWeight]
  have hprod_eq : ∏ i : Fin n, ∑ p ∈ allPaths G (A i) (B (σ i)), pathWeight G.w p =
      ∏ i : Fin n, ∑ p : { p : List V // p ∈ allPaths G (A i) (B (σ i)) }, pathWeight G.w p.1 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (Finset.sum_coe_sort (allPaths G (A i) (B (σ i))) (fun p => pathWeight G.w p)).symm
  rw [hprod_eq, Fintype.prod_sum, Finset.mul_sum]

/-- **Lindstrom-Gessel-Viennot Lemma (1973/1985)** (proved 100% from scratch):
    For any finite weighted DAG `G` on a finite linearly ordered vertex set `V` and any tuples of
    sources `A : Fin n → V` and sinks `B : Fin n → V`, the determinant of the path-weight matrix
    equals the signed sum over ONLY pairwise vertex-disjoint path systems! -/
theorem lindstrom_gessel_viennot {V R : Type*} [Fintype V] [LinearOrder V] [CommRing R]
    {n : ℕ} (G : DagGraph V R) (A B : Fin n → V) :
    Matrix.det (pathMatrix G A B) =
      ∑ s ∈ vertexDisjointSystems G A B,
        (Equiv.Perm.sign s.1 : R) * systemWeight s := by
  classical
  rw [det_pathMatrix_eq_sum_systems]
  let Disj := (Finset.univ : Finset (PathSystem G A B)).filter IsVertexDisjoint
  let Inter := (Finset.univ : Finset (PathSystem G A B)).filter fun s => ¬ IsVertexDisjoint s
  have hDisj_eq : Disj = vertexDisjointSystems G A B := by
    ext s; simp [Disj, vertexDisjointSystems]
  have hsplit : ∑ s : PathSystem G A B, (Equiv.Perm.sign s.1 : R) * systemWeight s =
      (∑ s ∈ Disj, (Equiv.Perm.sign s.1 : R) * systemWeight s) +
      (∑ s ∈ Inter, (Equiv.Perm.sign s.1 : R) * systemWeight s) := by
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ IsVertexDisjoint _).symm
  rw [hsplit]
  -- Prove the intersecting sum equals 0 via the canonical sign-reversing tail-swapping involution!
  suffices hzero : ∑ s ∈ Inter, (Equiv.Perm.sign s.1 : R) * systemWeight s = 0 by
    rw [hzero, add_zero, hDisj_eq]
  -- Define the set of intersecting vertices of s: {v : V | 2 ≤ |{k | v ∈ s.2 k}|}
  let interVerts : PathSystem G A B → Finset V := fun s =>
    Finset.univ.filter fun v => 2 ≤ (Finset.univ.filter fun k : Fin n => v ∈ (s.2 k).1).card
  have hinter_nonempty : ∀ s ∈ Inter, (interVerts s).Nonempty := by
    intro s hs
    have hnot : ¬ IsVertexDisjoint s := (Finset.mem_filter.mp hs).2
    unfold IsVertexDisjoint at hnot
    push Not at hnot
    obtain ⟨i, j, hij, v, hvi, hvj⟩ := hnot
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩⟩
    have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ.filter fun k => v ∈ (s.2 k).1 := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩
      · rw [Finset.mem_singleton.mp hk']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_pair hij] at hc
  -- Construct the explicit involution `inv : {s // s ∈ Inter} → {s // s ∈ Inter}` directly!
  let pickV : ∀ (s : PathSystem G A B), s ∈ Inter → V := fun s hs =>
    (interVerts s).min' (hinter_nonempty s hs)
  have hidx_card : ∀ (s : PathSystem G A B) (hs : s ∈ Inter),
      2 ≤ (Finset.univ.filter fun k : Fin n => pickV s hs ∈ (s.2 k).1).card := fun s hs =>
    (Finset.mem_filter.mp (Finset.min'_mem _ (hinter_nonempty s hs))).2
  let pickI : ∀ (s : PathSystem G A B), s ∈ Inter → Fin n := fun s hs =>
    let S := Finset.univ.filter fun k : Fin n => pickV s hs ∈ (s.2 k).1
    S.min' (Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega) (hidx_card s hs)))
  let pickJ : ∀ (s : PathSystem G A B), s ∈ Inter → Fin n := fun s hs =>
    let S := (Finset.univ.filter fun k : Fin n => pickV s hs ∈ (s.2 k).1).erase (pickI s hs)
    S.min' (Finset.card_pos.mp (by
      have hc := hidx_card s hs
      have hmi : pickI s hs ∈ Finset.univ.filter fun k : Fin n => pickV s hs ∈ (s.2 k).1 :=
        Finset.min'_mem _ _
      dsimp only [S]
      rw [Finset.card_erase_of_mem hmi]
      omega))
  -- Core swap construction at canonical (v₀, i₀, j₀)!
  have hswap_step : ∀ (s : PathSystem G A B) (hs : s ∈ Inter),
      ∃ (t : PathSystem G A B) (ht : t ∈ Inter),
        t.1 = s.1 * Equiv.swap (pickI s hs) (pickJ s hs) ∧
        systemWeight t = systemWeight s ∧
        pickV t ht = pickV s hs ∧
        pickI t ht = pickI s hs ∧
        pickJ t ht = pickJ s hs ∧
        (∀ k : Fin n, k ≠ pickI s hs → k ≠ pickJ s hs → (t.2 k).1 = (s.2 k).1) ∧
        (∃ preI sufI preJ sufJ : List V,
          (s.2 (pickI s hs)).1 = preI ++ pickV s hs :: sufI ∧
          (s.2 (pickJ s hs)).1 = preJ ++ pickV s hs :: sufJ ∧
          (t.2 (pickI s hs)).1 = preI ++ pickV s hs :: sufJ ∧
          (t.2 (pickJ s hs)).1 = preJ ++ pickV s hs :: sufI) := by
    intro s hs
    set v₀ := pickV s hs
    set i₀ := pickI s hs
    set j₀ := pickJ s hs
    have hi₀_mem : v₀ ∈ (s.2 i₀).1 :=
      (Finset.mem_filter.mp (Finset.min'_mem _ (Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega) (hidx_card s hs))))).2
    have hj₀_er : j₀ ∈ (Finset.univ.filter fun k : Fin n => v₀ ∈ (s.2 k).1).erase i₀ :=
      Finset.min'_mem _ _
    have hij : i₀ ≠ j₀ := (Finset.mem_erase.mp hj₀_er).1.symm
    have hj₀_mem : v₀ ∈ (s.2 j₀).1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj₀_er).2).2
    have hpi : IsDagPath G (A i₀) (B (s.1 i₀)) (s.2 i₀).1 := (mem_allPaths G _ _ _).mp (s.2 i₀).2
    have hpj : IsDagPath G (A j₀) (B (s.1 j₀)) (s.2 j₀).1 := (mem_allPaths G _ _ _).mp (s.2 j₀).2
    obtain ⟨preI, sufI, hI_eq, hpreI, hsufI, hwtI⟩ := split_dagPath hpi hi₀_mem
    obtain ⟨preJ, sufJ, hJ_eq, hpreJ, hsufJ, hwtJ⟩ := split_dagPath hpj hj₀_mem
    obtain ⟨hIJ_path, hIJ_wt⟩ := join_dagPath hpreI hsufJ
    obtain ⟨hJI_path, hJI_wt⟩ := join_dagPath hpreJ hsufI
    let σ' : Equiv.Perm (Fin n) := s.1 * Equiv.swap i₀ j₀
    have hσ'I : σ' i₀ = s.1 j₀ := by simp [σ']
    have hσ'J : σ' j₀ = s.1 i₀ := by simp [σ']
    have hσ'other : ∀ k : Fin n, k ≠ i₀ → k ≠ j₀ → σ' k = s.1 k := fun k h1 h2 => by
      simp [σ', Equiv.swap_apply_of_ne_of_ne h1 h2]
    let P' : ∀ k : Fin n, { p : List V // p ∈ allPaths G (A k) (B (σ' k)) } := fun k =>
      if h1 : k = i₀ then
        ⟨preI ++ v₀ :: sufJ, by rw [h1, hσ'I, mem_allPaths]; exact hIJ_path⟩
      else if h2 : k = j₀ then
        ⟨preJ ++ v₀ :: sufI, by rw [h2, hσ'J, mem_allPaths]; exact hJI_path⟩
      else
        ⟨(s.2 k).1, by rw [hσ'other k h1 h2]; exact (s.2 k).2⟩
    let t : PathSystem G A B := ⟨σ', P'⟩
    have htI : (t.2 i₀).1 = preI ++ v₀ :: sufJ := by simp [t, P']
    have htJ : (t.2 j₀).1 = preJ ++ v₀ :: sufI := by simp [t, P', hij.symm]
    have htO : ∀ k : Fin n, k ≠ i₀ → k ≠ j₀ → (t.2 k).1 = (s.2 k).1 := fun k h1 h2 => by
      simp [t, P', h1, h2]
    -- Key invariance: for EVERY vertex u, |{k | u ∈ t.2 k}| = |{k | u ∈ s.2 k}|!
    have hcount_eq : ∀ u : V,
        (Finset.univ.filter fun k : Fin n => u ∈ (t.2 k).1).card =
        (Finset.univ.filter fun k : Fin n => u ∈ (s.2 k).1).card := by
      intro u
      have hsplit_card : ∀ (f : Fin n → Prop) [DecidablePred f],
          (Finset.univ.filter f).card =
            (if f i₀ then 1 else 0) + (if f j₀ then 1 else 0) +
            ((Finset.univ.erase i₀).erase j₀ |>.filter f).card := by
        intro f _
        have hj_in : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
        rw [Finset.card_filter,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase (Finset.univ.erase i₀) _ hj_in,
            Finset.card_filter]
        ring
      rw [hsplit_card, hsplit_card]
      have hrest : (((Finset.univ.erase i₀).erase j₀).filter fun k => u ∈ (t.2 k).1) =
          (((Finset.univ.erase i₀).erase j₀).filter fun k => u ∈ (s.2 k).1) := by
        refine Finset.filter_congr fun k hk => ?_
        have hk2 := Finset.mem_erase.mp hk
        have hk1 := Finset.mem_erase.mp hk2.2
        rw [htO k hk1.1 hk2.1]
      rw [hrest]
      -- Now compare (u ∈ t.2 i₀, u ∈ t.2 j₀) vs (u ∈ s.2 i₀, u ∈ s.2 j₀) using rank trichotomy!
      have hrankI := rank_split_lt hpi hI_eq
      have hrankJ := rank_split_lt hpj hJ_eq
      rw [htI, htJ, hI_eq, hJ_eq]
      by_cases hlt : G.rank u < G.rank v₀
      · have hnsI : u ∉ sufI := fun hm => lt_asymm hlt (hrankI.2 u hm)
        have hnsJ : u ∉ sufJ := fun hm => lt_asymm hlt (hrankJ.2 u hm)
        have hnv : u ≠ v₀ := fun h => lt_irrefl _ (h ▸ hlt)
        simp [hnsI, hnsJ, hnv]
      · by_cases hgt : G.rank v₀ < G.rank u
        · have hnpI : u ∉ preI := fun hm => lt_asymm hgt (hrankI.1 u hm)
          have hnpJ : u ∉ preJ := fun hm => lt_asymm hgt (hrankJ.1 u hm)
          have hnv : u ≠ v₀ := fun h => lt_irrefl _ (h ▸ hgt)
          simp only [List.mem_append, List.mem_cons, hnpI, hnpJ, hnv, false_or]
          omega
        · have heqr : G.rank u = G.rank v₀ := by omega
          have hnpI : u ∉ preI := fun hm => ne_of_lt (hrankI.1 u hm) heqr
          have hnpJ : u ∉ preJ := fun hm => ne_of_lt (hrankJ.1 u hm) heqr
          have hnsI : u ∉ sufI := fun hm => ne_of_gt (hrankI.2 u hm) heqr
          have hnsJ : u ∉ sufJ := fun hm => ne_of_gt (hrankJ.2 u hm) heqr
          simp [hnpI, hnpJ, hnsI, hnsJ]
    have hiv_eq : interVerts t = interVerts s := by
      ext u; simp only [interVerts, Finset.mem_filter, Finset.mem_univ, true_and, hcount_eq]
    have ht_inter : t ∈ Inter := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, fun hdisj => ?_⟩
      exact hdisj i₀ j₀ hij v₀ (by rw [htI]; simp) (by rw [htJ]; simp)
    have hpV_eq : pickV t ht_inter = v₀ := by
      simp only [pickV, v₀, hiv_eq]
    have hidx_set_eq : (Finset.univ.filter fun k : Fin n => pickV t ht_inter ∈ (t.2 k).1) =
        (Finset.univ.filter fun k : Fin n => v₀ ∈ (s.2 k).1) := by
      rw [hpV_eq]
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : k = i₀
      · subst h1; simp [htI, hi₀_mem]
      · by_cases h2 : k = j₀
        · subst h2; simp [htJ, hj₀_mem]
        · rw [htO k h1 h2]
    have hmin_congr : ∀ {A B : Finset (Fin n)}
        (hA : A.Nonempty) (hB : B.Nonempty), A = B → A.min' hA = B.min' hB := by
      rintro A _ _ _ rfl; rfl
    have hpI_eq : pickI t ht_inter = i₀ := by
      dsimp only [pickI, i₀]
      exact hmin_congr _ _ hidx_set_eq
    have hpJ_eq : pickJ t ht_inter = j₀ := by
      dsimp only [pickJ, j₀]
      exact hmin_congr _ _ (by rw [hidx_set_eq, hpI_eq])
    have hwt_eq : systemWeight t = systemWeight s := by
      unfold systemWeight
      have hj_in : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase (Finset.univ.erase i₀) _ hj_in,
          ← Finset.mul_prod_erase Finset.univ (fun k => pathWeight G.w (s.2 k).1) (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun k => pathWeight G.w (s.2 k).1) hj_in]
      have hprod_rest : ∏ k ∈ (Finset.univ.erase i₀).erase j₀, pathWeight G.w (t.2 k).1 =
          ∏ k ∈ (Finset.univ.erase i₀).erase j₀, pathWeight G.w (s.2 k).1 := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hk2 := Finset.mem_erase.mp hk
        have hk1 := Finset.mem_erase.mp hk2.2
        rw [htO k hk1.1 hk2.1]
      rw [hprod_rest, htI, htJ, hIJ_wt, hJI_wt, hwtI, hwtJ]
      ring
    exact ⟨t, ht_inter, rfl, hwt_eq, hpV_eq, hpI_eq, hpJ_eq, htO,
      ⟨preI, sufI, preJ, sufJ, hI_eq, hJ_eq, htI, htJ⟩⟩
  -- Package `inv : {s // s ∈ Inter} → {s // s ∈ Inter}` using Classical.choose on hswap_step!
  let inv : { s : PathSystem G A B // s ∈ Inter } → { s : PathSystem G A B // s ∈ Inter } := fun s =>
    ⟨Classical.choose (hswap_step s.1 s.2), Classical.choose (Classical.choose_spec (hswap_step s.1 s.2))⟩
  have hinv_invol : ∀ s : { s : PathSystem G A B // s ∈ Inter }, inv (inv s) = s := by
    intro s
    have h1 := Classical.choose_spec (Classical.choose_spec (hswap_step s.1 s.2))
    let t := inv s
    have h2 := Classical.choose_spec (Classical.choose_spec (hswap_step t.1 t.2))
    let u := inv t
    -- Show u.1 = s.1 (same permutation AND same paths!)
    have hσu : u.1.1 = s.1.1 := by
      have h1σ : t.1.1 = s.1.1 * Equiv.swap (pickI s.1 s.2) (pickJ s.1 s.2) := h1.1
      have h2σ : u.1.1 = t.1.1 * Equiv.swap (pickI t.1 t.2) (pickJ t.1 t.2) := h2.1
      have hpi_eq : pickI t.1 t.2 = pickI s.1 s.2 := h1.2.2.2.1
      have hpj_eq : pickJ t.1 t.2 = pickJ s.1 s.2 := h1.2.2.2.2.1
      rw [h2σ, h1σ, hpi_eq, hpj_eq, mul_assoc, Equiv.swap_mul_self, mul_one]
    have hpath_u : ∀ k : Fin n, (u.1.2 k).1 = (s.1.2 k).1 := by
      intro k
      set v₀ := pickV s.1 s.2
      set i₀ := pickI s.1 s.2
      set j₀ := pickJ s.1 s.2
      have hpi_eq : pickI t.1 t.2 = i₀ := h1.2.2.2.1
      have hpj_eq : pickJ t.1 t.2 = j₀ := h1.2.2.2.2.1
      have hpv_eq : pickV t.1 t.2 = v₀ := h1.2.2.1
      obtain ⟨preI, sufI, preJ, sufJ, hsI, hsJ, htI, htJ⟩ := h1.2.2.2.2.2.2
      obtain ⟨preI', sufI', preJ', sufJ', htI', htJ', huI, huJ⟩ := h2.2.2.2.2.2.2
      change (t.1.2 i₀).1 = preI ++ v₀ :: sufJ at htI
      change (t.1.2 j₀).1 = preJ ++ v₀ :: sufI at htJ
      change (u.1.2 (pickI t.1 t.2)).1 = preI' ++ pickV t.1 t.2 :: sufJ' at huI
      change (u.1.2 (pickJ t.1 t.2)).1 = preJ' ++ pickV t.1 t.2 :: sufI' at huJ
      rw [hpi_eq, hpv_eq] at htI' huI
      rw [hpj_eq, hpv_eq] at htJ' huJ
      have hnd_tI : (t.1.2 i₀).1.Nodup := isDagPath_nodup ((mem_allPaths G _ _ _).mp (t.1.2 i₀).2)
      have hnd_tJ : (t.1.2 j₀).1.Nodup := isDagPath_nodup ((mem_allPaths G _ _ _).mp (t.1.2 j₀).2)
      obtain ⟨hpreI_eq, hsufJ_eq⟩ := split_unique_of_nodup hnd_tI htI htI'
      obtain ⟨hpreJ_eq, hsufI_eq⟩ := split_unique_of_nodup hnd_tJ htJ htJ'
      by_cases hki : k = i₀
      · subst hki; rw [huI, ← hpreI_eq, ← hsufI_eq, ← hsI]
      · by_cases hkj : k = j₀
        · subst hkj; rw [huJ, ← hpreJ_eq, ← hsufJ_eq, ← hsJ]
        · have h1o := h1.2.2.2.2.2.1 k hki hkj
          have h2o := h2.2.2.2.2.2.1 k (by rw [hpi_eq]; exact hki) (by rw [hpj_eq]; exact hkj)
          exact h2o.trans h1o
    apply Subtype.ext
    cases hu_eq : u.1 with
    | mk σu Pu =>
      cases hs_eq : s.1 with
      | mk σs Ps =>
        have hσeq : σu = σs := by simpa [hu_eq, hs_eq] using hσu
        subst hσeq
        congr 1
        funext k
        apply Subtype.ext
        have hk := hpath_u k
        rw [hu_eq, hs_eq] at hk
        exact hk
  have hinv_neg : ∀ s : { s : PathSystem G A B // s ∈ Inter },
      (Equiv.Perm.sign (inv s).1.1 : R) * systemWeight (inv s).1 =
      - ((Equiv.Perm.sign s.1.1 : R) * systemWeight s.1) := by
    intro s
    have h1 := Classical.choose_spec (Classical.choose_spec (hswap_step s.1 s.2))
    have hj_er : pickJ s.1 s.2 ∈ (Finset.univ.filter fun k : Fin n => pickV s.1 s.2 ∈ (s.1.2 k).1).erase (pickI s.1 s.2) :=
      Finset.min'_mem _ _
    have hij : pickI s.1 s.2 ≠ pickJ s.1 s.2 := (Finset.mem_erase.mp hj_er).1.symm
    change (Equiv.Perm.sign (inv s).1.1 : R) * systemWeight (inv s).1 = _
    rw [h1.1, h1.2.1, map_mul, Equiv.Perm.sign_swap hij]
    push_cast
    ring
  -- Any sum with a fixed-point-free sign-reversing involution (even over char 2? Wait: use Fintype.sum_involution
  -- or prove 2 * S = 0? No! Pair up {s, inv s} directly using LinearOrder on PathSystem? No: partition Inter into pairs!)
  -- WAIT: To work over EVERY CommRing R (including characteristic 2!!), notice inv has NO fixed points
  -- because (inv s).1.1 = s.1.1 * swap i₀ j₀ ≠ s.1.1!
  -- And on ANY finite set with a fixed-point-free involution `f` where `g (f x) = - g x`,
  -- ∑ x, g x = 0 EVEN IN CHARACTERISTIC 2 (split into pairs {x, f x} via Finset.sum_involution)!
  have hinv_ne : ∀ s : { s : PathSystem G A B // s ∈ Inter }, inv s ≠ s := by
    intro s heq
    have h1 := Classical.choose_spec (Classical.choose_spec (hswap_step s.1 s.2))
    have hj_er : pickJ s.1 s.2 ∈ (Finset.univ.filter fun k : Fin n => pickV s.1 s.2 ∈ (s.1.2 k).1).erase (pickI s.1 s.2) :=
      Finset.min'_mem _ _
    have hij : pickI s.1 s.2 ≠ pickJ s.1 s.2 := (Finset.mem_erase.mp hj_er).1.symm
    have hσeq : (inv s).1.1 = s.1.1 := congrArg (fun x => x.1.1) heq
    rw [h1.1] at hσeq
    have hsw : Equiv.swap (pickI s.1 s.2) (pickJ s.1 s.2) = 1 := mul_left_cancel (hσeq.trans (mul_one _).symm)
    have : (Equiv.swap (pickI s.1 s.2) (pickJ s.1 s.2)) (pickI s.1 s.2) = (1 : Equiv.Perm (Fin n)) (pickI s.1 s.2) :=
      congrArg (fun e => e (pickI s.1 s.2)) hsw
    simp at this
    exact hij this.symm
  rw [← Finset.sum_coe_sort Inter (fun s => (Equiv.Perm.sign s.1 : R) * systemWeight s)]
  refine Finset.sum_involution (fun s _ => inv s) ?_ ?_ (fun _ _ => Finset.mem_univ _) (fun s _ => hinv_invol s)
  · intro s _
    rw [hinv_neg s, add_neg_cancel]
  · intro s _ _
    exact hinv_ne s

end GesselViennot
