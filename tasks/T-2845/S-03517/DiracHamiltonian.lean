import Mathlib

/-!
# Dirac's Hamiltonian Cycle Theorem (1952)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `dirac_diameter_le_two`: Under Dirac's minimum-degree condition `2 * G.degree v ≥ Fintype.card V`
   on a finite simple graph `G` with `n = Fintype.card V ≥ 3`, every pair of distinct vertices is
   either adjacent or shares a common neighbor (hence `G` is connected of diameter `≤ 2`).
2. `dirac_hamiltonian_cycle`: **Dirac's Theorem (1952)** — every finite simple graph `G` on
   `n = Fintype.card V ≥ 3` vertices with `∀ v, n ≤ 2 * G.degree v` contains a **Hamiltonian cycle**,
   represented explicitly as a bijection `c : Fin n → V` such that every cyclic step
   `c i` to `c ⟨(i.val + 1) % n, _⟩` is an edge of `G`.
-/

namespace DiracHamiltonian

open Finset SimpleGraph

/-- A simple path in `G` of length `k` as an injective map `f : Fin k → V` with adjacent steps. -/
def IsSimplePath {V : Type*} (G : SimpleGraph V) (k : ℕ) (f : Fin k → V) : Prop :=
  Function.Injective f ∧
  ∀ i : Fin k, (h : i.val + 1 < k) → G.Adj (f i) (f ⟨i.val + 1, h⟩)

/-- A simple cycle in `G` of length `k` (`k ≥ 3`) as an injective cyclic map `c : Fin k → V`. -/
def IsSimpleCycle {V : Type*} (G : SimpleGraph V) (k : ℕ) (c : Fin k → V) : Prop :=
  3 ≤ k ∧ Function.Injective c ∧
  ∀ i : Fin k, G.Adj (c i) (c ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

/-- **Diameter `≤ 2` under Dirac's condition**:
    If `∀ v, Fintype.card V ≤ 2 * G.degree v`, any two distinct non-adjacent vertices share a
    common neighbor. -/
theorem dirac_diameter_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdirac : ∀ v : V, Fintype.card V ≤ 2 * G.degree v)
    (u v : V) (huv : u ≠ v) :
    G.Adj u v ∨ ∃ w : V, G.Adj u w ∧ G.Adj w v := by
  by_cases hadj : G.Adj u v
  · exact Or.inl hadj
  · right
    let Nu := G.neighborFinset u
    let Nv := G.neighborFinset v
    have hsub : Nu ∪ Nv ⊆ (Finset.univ.erase u).erase v := by
      intro x hx
      rw [Finset.mem_erase, Finset.mem_erase]
      rcases Finset.mem_union.mp hx with hxu | hxv
      · have h1 : G.Adj u x := (G.mem_neighborFinset u x).mp hxu
        exact ⟨fun h => hadj (h ▸ h1), fun h => G.ne_of_adj h1 h.symm, Finset.mem_univ x⟩
      · have h2 : G.Adj v x := (G.mem_neighborFinset v x).mp hxv
        exact ⟨fun h => G.ne_of_adj h2 h.symm, fun h => hadj (h ▸ h2.symm), Finset.mem_univ x⟩
    have hcard_target : ((Finset.univ.erase u).erase v).card = Fintype.card V - 2 := by
      have hv_in : v ∈ (Finset.univ : Finset V).erase u :=
        Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ]
      omega
    have hunion_le : (Nu ∪ Nv).card ≤ Fintype.card V - 2 := by
      rw [← hcard_target]
      exact Finset.card_le_card hsub
    have hsum : Fintype.card V ≤ Nu.card + Nv.card := by
      have h1 : Fintype.card V ≤ 2 * Nu.card := by simpa [Nu, G.card_neighborFinset_eq_degree] using hdirac u
      have h2 : Fintype.card V ≤ 2 * Nv.card := by simpa [Nv, G.card_neighborFinset_eq_degree] using hdirac v
      omega
    have hpos_card : 2 ≤ Fintype.card V := by
      have hsub2 : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have h2 : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
      have hle := Finset.card_le_card hsub2
      rw [h2, Finset.card_univ] at hle
      exact hle
    have hinter_pos : 0 < (Nu ∩ Nv).card := by
      have hinc := Finset.card_union_add_card_inter Nu Nv
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hinter_pos
    rcases Finset.mem_inter.mp hw with ⟨hwu, hwv⟩
    exact ⟨w, (G.mem_neighborFinset u w).mp hwu, ((G.mem_neighborFinset v w).mp hwv).symm⟩

private lemma max_path_endpoints_in_range {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (f : Fin k → V) (hf : IsSimplePath G k f)
    (hmax : ∀ (m : ℕ) (g : Fin m → V), IsSimplePath G m g → m ≤ k) :
    (∀ w : V, G.Adj (f ⟨0, by omega⟩) w → ∃ i : Fin k, f i = w) ∧
    (∀ w : V, G.Adj (f ⟨k - 1, by omega⟩) w → ∃ i : Fin k, f i = w) := by
  constructor
  · intro w hw
    by_contra hnot
    push Not at hnot
    let g : Fin (k + 1) → V := fun j =>
      if h : j.val = 0 then w else f ⟨j.val - 1, by omega⟩
    have hg : IsSimplePath G (k + 1) g := by
      refine ⟨?_, ?_⟩
      · intro i j hij
        dsimp only [g] at hij
        split_ifs at hij with hi hj hj
        · exact Fin.ext (by omega)
        · exact (hnot ⟨j.val - 1, by omega⟩ hij.symm).elim
        · exact (hnot ⟨i.val - 1, by omega⟩ hij).elim
        · have heq := hf.1 hij
          exact Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
      · intro i hi
        dsimp only [g]
        have hne : i.val + 1 ≠ 0 := by omega
        by_cases hi0 : i.val = 0
        · simp only [hi0, Nat.zero_add, one_ne_zero, ↓reduceDIte]
          convert hw.symm using 2
        · simp only [hi0, hne, ↓reduceDIte]
          have hstep := hf.2 ⟨i.val - 1, by omega⟩ (by dsimp; omega)
          convert hstep using 2
          exact Fin.ext (by dsimp; omega)
    have hle := hmax (k + 1) g hg
    omega
  · intro w hw
    by_contra hnot
    push Not at hnot
    let g : Fin (k + 1) → V := fun j =>
      if h : j.val < k then f ⟨j.val, h⟩ else w
    have hg : IsSimplePath G (k + 1) g := by
      refine ⟨?_, ?_⟩
      · intro i j hij
        dsimp only [g] at hij
        split_ifs at hij with hi hj hj
        · have heq := hf.1 hij
          exact Fin.ext (by have := congrArg Fin.val heq; simp at this; exact this)
        · exact (hnot ⟨i.val, hi⟩ hij).elim
        · exact (hnot ⟨j.val, hj⟩ hij.symm).elim
        · exact Fin.ext (by omega)
      · intro i hi
        dsimp only [g]
        have hi_lt : i.val < k := by omega
        by_cases hnext : i.val + 1 < k
        · simp only [hi_lt, hnext, ↓reduceDIte]
          exact hf.2 ⟨i.val, hi_lt⟩ hnext
        · simp only [hi_lt, hnext, ↓reduceDIte]
          have hidx : (⟨i.val, hi_lt⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]
          exact hw
    have hle := hmax (k + 1) g hg
    omega

/-- **Dirac's Crossover Cycle Lemma**:
    A maximum-length simple path in a Dirac graph (with `n ≥ 3`) rearranges into a simple cycle on
    the exact same vertex set. -/
private lemma cycle_of_max_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V)
    (hdirac : ∀ v : V, Fintype.card V ≤ 2 * G.degree v)
    (k : ℕ) (hk1 : 1 ≤ k) (f : Fin k → V) (hf : IsSimplePath G k f)
    (hmax : ∀ (m : ℕ) (g : Fin m → V), IsSimplePath G m g → m ≤ k) :
    ∃ c : Fin k → V, IsSimpleCycle G k c := by
  obtain ⟨h0_in, hlast_in⟩ := max_path_endpoints_in_range G k hk1 f hf hmax
  let v0 : V := f ⟨0, by omega⟩
  let vL : V := f ⟨k - 1, by omega⟩
  have hk_le_n : k ≤ Fintype.card V := by
    have h := Fintype.card_le_of_injective f hf.1
    simpa using h
  have hdeg0_le : G.degree v0 + 1 ≤ k := by
    have hsub : insert v0 (G.neighborFinset v0) ⊆ Finset.univ.image f := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hmem
      · exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      · obtain ⟨i, hi⟩ := h0_in x ((G.mem_neighborFinset v0 x).mp hmem)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
    have hnot : v0 ∉ G.neighborFinset v0 := G.notMem_neighborFinset_self v0
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, G.card_neighborFinset_eq_degree,
      Finset.card_image_of_injective _ hf.1, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hk3 : 3 ≤ k := by
    have := hdirac v0
    omega
  by_cases hadj_ends : G.Adj vL v0
  · refine ⟨f, hk3, hf.1, fun i => ?_⟩
    by_cases hlast : i.val + 1 < k
    · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt hlast
      have hidx : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨i.val + 1, hlast⟩ :=
        Fin.ext hmod
      rw [hidx]
      exact hf.2 i hlast
    · have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hmod : (i.val + 1) % k = 0 := by
        have : i.val + 1 = k := by omega
        rw [this, Nat.mod_self]
      have hidx : (⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin k) = ⟨0, by omega⟩ :=
        Fin.ext hmod
      have hfi : f i = vL := congrArg f hi_eq
      rw [hidx, hfi]
      exact hadj_ends
  · -- Pigeonhole crossover index i ∈ Fin (k - 1) with G.Adj v0 (f (i+1)) ∧ G.Adj (f i) vL
    let A : Finset (Fin (k - 1)) :=
      Finset.univ.filter fun i => G.Adj v0 (f ⟨i.val + 1, by omega⟩)
    let B : Finset (Fin (k - 1)) :=
      Finset.univ.filter fun i => G.Adj (f ⟨i.val, by omega⟩) vL
    have hA_card : A.card = G.degree v0 := by
      have himg : A.image (fun i : Fin (k - 1) => f ⟨i.val + 1, by omega⟩) = G.neighborFinset v0 := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          G.mem_neighborFinset, A]
        constructor
        · rintro ⟨i, hadj, rfl⟩; exact hadj
        · intro hadj
          obtain ⟨j, rfl⟩ := h0_in x hadj
          have hj0 : j.val ≠ 0 := by
            intro h0
            have hjeq : j = ⟨0, by omega⟩ := Fin.ext h0
            rw [hjeq] at hadj
            exact G.ne_of_adj hadj rfl
          refine ⟨⟨j.val - 1, by omega⟩, ?_, ?_⟩
          · have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
            rwa [hidx]
          · congr 1; exact Fin.ext (by dsimp; omega)
      have hinj : Set.InjOn (fun i : Fin (k - 1) => f ⟨i.val + 1, by omega⟩) (A : Set (Fin (k - 1))) := by
        intro i _ j _ hij
        have := congrArg Fin.val (hf.1 hij)
        simp at this
        exact Fin.ext (by omega)
      rw [← G.card_neighborFinset_eq_degree, ← himg, Finset.card_image_of_injOn hinj]
    have hB_card : B.card = G.degree vL := by
      have himg : B.image (fun i : Fin (k - 1) => f ⟨i.val, by omega⟩) = G.neighborFinset vL := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          G.mem_neighborFinset, B]
        constructor
        · rintro ⟨i, hadj, rfl⟩; exact hadj.symm
        · intro hadj
          obtain ⟨j, rfl⟩ := hlast_in x hadj
          have hjL : j.val ≠ k - 1 := by
            intro hL
            have hjeq : j = ⟨k - 1, by omega⟩ := Fin.ext hL
            rw [hjeq] at hadj
            exact G.ne_of_adj hadj rfl
          refine ⟨⟨j.val, by omega⟩, hadj.symm, rfl⟩
      have hinj : Set.InjOn (fun i : Fin (k - 1) => f ⟨i.val, by omega⟩) (B : Set (Fin (k - 1))) := by
        intro i _ j _ hij
        have := congrArg Fin.val (hf.1 hij)
        simp at this
        exact Fin.ext this
      rw [← G.card_neighborFinset_eq_degree, ← himg, Finset.card_image_of_injOn hinj]
    have hinter_pos : 0 < (A ∩ B).card := by
      have hunion_le : (A ∪ B).card ≤ k - 1 := by
        have h := Finset.card_le_univ (A ∪ B)
        simpa using h
      have hinc := Finset.card_union_add_card_inter A B
      have hd0 := hdirac v0
      have hdL := hdirac vL
      omega
    obtain ⟨m, hm⟩ := Finset.card_pos.mp hinter_pos
    have hmA : G.Adj v0 (f ⟨m.val + 1, by omega⟩) := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2
    have hmB : G.Adj (f ⟨m.val, by omega⟩) vL := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
    -- Construct the flipped cycle: 0..m unchanged, then m+1..k-1 reversed (so m+1 ↦ k-1, ..., k-1 ↦ m+1)
    let perm : Fin k → Fin k := fun j =>
      if h : j.val ≤ m.val then j else ⟨k + m.val - j.val, by omega⟩
    have hperm_inj : Function.Injective perm := by
      intro i j hij
      dsimp only [perm] at hij
      split_ifs at hij with hi hj hj
      · exact hij
      · have := congrArg Fin.val hij; simp at this; omega
      · have := congrArg Fin.val hij; simp at this; omega
      · have := congrArg Fin.val hij; simp at this; exact Fin.ext (by omega)
    let c : Fin k → V := fun j => f (perm j)
    refine ⟨c, hk3, hf.1.comp hperm_inj, fun j => ?_⟩
    by_cases hj_lt : j.val < m.val
    · -- Inside prefix 0..m-1: perm j = j, perm (j+1) = j+1
      have hmod : (j.val + 1) % k = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hp1 : perm j = j := by simp [perm, le_of_lt hj_lt]
      have hp2 : perm ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = ⟨j.val + 1, by omega⟩ := by
        simp [perm, hmod, show j.val + 1 ≤ m.val by omega]
      dsimp only [c]
      rw [hp1, hp2]
      exact hf.2 j (by omega)
    · by_cases hjm : j.val = m.val
      · -- Crossing edge from m to m+1: perm m = m, perm (m+1) = k - 1!
        have hmod : (j.val + 1) % k = m.val + 1 := by
          rw [hjm]; exact Nat.mod_eq_of_lt (by omega)
        have hp1 : perm j = ⟨m.val, by omega⟩ := by
          dsimp only [perm]
          simp only [show j.val ≤ m.val by omega, ↓reduceDIte]
          exact Fin.ext hjm
        have hp2 : perm ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = ⟨k - 1, by omega⟩ := by
          dsimp only [perm]
          simp only [hmod, show ¬ (m.val + 1 ≤ m.val) by omega, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        dsimp only [c]
        rw [hp1, hp2]
        exact hmB
      · by_cases hj_last : j.val + 1 < k
        · -- Inside reversed suffix m+1..k-2: perm j = k + m - j, perm (j+1) = k + m - j - 1
          have hmod : (j.val + 1) % k = j.val + 1 := Nat.mod_eq_of_lt hj_last
          have hp1 : perm j = ⟨k + m.val - j.val, by omega⟩ := by
            dsimp only [perm]; simp [show ¬ (j.val ≤ m.val) by omega]
          have hp2 : perm ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ =
              ⟨k + m.val - (j.val + 1), by omega⟩ := by
            dsimp only [perm]; simp [hmod, show ¬ (j.val + 1 ≤ m.val) by omega]
          dsimp only [c]
          rw [hp1, hp2]
          have hstep := hf.2 ⟨k + m.val - (j.val + 1), by omega⟩ (by dsimp; omega)
          have hidx : (⟨k + m.val - (j.val + 1) + 1, by omega⟩ : Fin k) =
              ⟨k + m.val - j.val, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx] at hstep
          exact hstep.symm
        · -- Closing edge from k-1 back to 0: perm (k-1) = m + 1, perm 0 = 0!
          have hj_eq : j.val = k - 1 := by omega
          have hmod : (j.val + 1) % k = 0 := by
            have : j.val + 1 = k := by omega
            rw [this, Nat.mod_self]
          have hp1 : perm j = ⟨m.val + 1, by omega⟩ := by
            dsimp only [perm]
            simp only [show ¬ (j.val ≤ m.val) by omega, ↓reduceDIte]
            exact Fin.ext (by dsimp; omega)
          have hp2 : perm ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = ⟨0, by omega⟩ := by
            dsimp only [perm]
            simp only [hmod, Nat.zero_le, ↓reduceDIte]
          dsimp only [c]
          rw [hp1, hp2]
          exact hmA.symm

/-- **Dirac's Hamiltonian Cycle Theorem (1952)** (proved 100% from scratch):
    Every finite simple graph `G` on `n = Fintype.card V ≥ 3` vertices satisfying
    `∀ v, n ≤ 2 * G.degree v` has a Hamiltonian cycle: a bijection `c : Fin n → V` such that
    `∀ i : Fin n, G.Adj (c i) (c ⟨(i.val + 1) % n, _⟩)`. -/
theorem dirac_hamiltonian_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V)
    (hdirac : ∀ v : V, Fintype.card V ≤ 2 * G.degree v) :
    ∃ c : Fin (Fintype.card V) → V,
      Function.Bijective c ∧
      ∀ i : Fin (Fintype.card V),
        G.Adj (c i) (c ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩) := by
  classical
  -- Existence of a maximum-length simple path
  let Lset : Finset ℕ :=
    (Finset.range (Fintype.card V + 1)).filter fun k => ∃ f : Fin k → V, IsSimplePath G k f
  have h1_mem : 1 ∈ Lset := by
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v0⟩ := hne
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    refine ⟨fun _ => v0, fun i j _ => Fin.ext (by omega), fun i hi => by omega⟩
  obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image Lset id ⟨1, h1_mem⟩
  have hk1 : 1 ≤ k := hk_max 1 h1_mem
  obtain ⟨f, hf⟩ := (Finset.mem_filter.mp hk_mem).2
  have hmax : ∀ (m : ℕ) (g : Fin m → V), IsSimplePath G m g → m ≤ k := by
    intro m g hg
    have hm_le : m ≤ Fintype.card V := by
      have := Fintype.card_le_of_injective g hg.1
      simpa using this
    exact hk_max m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨g, hg⟩⟩)
  -- Convert the maximum-length path into a k-cycle c
  obtain ⟨c, hk3, hc_inj, hc_adj⟩ := cycle_of_max_path G hn hdirac k hk1 f hf hmax
  -- Prove k = Fintype.card V: otherwise diameter ≤ 2 yields a vertex outside c adjacent to c, extending length to k + 1!
  have hk_eq : k = Fintype.card V := by
    have hk_le : k ≤ Fintype.card V := by
      have := Fintype.card_le_of_injective c hc_inj
      simpa using this
    by_contra hne
    have hk_lt : k < Fintype.card V := lt_of_le_of_ne hk_le hne
    have hcard_img : (Finset.univ.image c).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin, Finset.card_univ]
      exact hk_lt
    have hex_out : ∃ u : V, u ∉ Finset.univ.image c := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ Finset.univ.image c := fun x _ => hall x
      have := Finset.card_le_card hsub
      omega
    obtain ⟨u, hu_out⟩ := hex_out
    let c0 : V := c ⟨0, by omega⟩
    have hu_ne : u ≠ c0 := fun h => hu_out (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, h.symm⟩)
    -- Find (x ∉ image c, j : Fin k) with G.Adj x (c j)
    have hbridge : ∃ (x : V) (j : Fin k), x ∉ Finset.univ.image c ∧ G.Adj x (c j) := by
      rcases dirac_diameter_le_two G hdirac u c0 hu_ne with hadj | ⟨w, huw, hwc0⟩
      · exact ⟨u, ⟨0, by omega⟩, hu_out, hadj⟩
      · by_cases hw_in : w ∈ Finset.univ.image c
        · rcases Finset.mem_image.mp hw_in with ⟨j, _, rfl⟩
          exact ⟨u, j, hu_out, huw⟩
        · exact ⟨w, ⟨0, by omega⟩, hw_in, hwc0⟩
    obtain ⟨x, j0, hx_out, hx_adj⟩ := hbridge
    -- Extend cycle c into a simple path of length k + 1: x, c(j0), c(j0+1), ..., c(j0+k-1)!
    let g : Fin (k + 1) → V := fun i =>
      if h : i.val = 0 then x else c ⟨(j0.val + (i.val - 1)) % k, Nat.mod_lt _ (by omega)⟩
    have hg : IsSimplePath G (k + 1) g := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        dsimp only [g] at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (by omega)
        · exact (hx_out (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab.symm⟩)).elim
        · exact (hx_out (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab⟩)).elim
        · have heq := congrArg Fin.val (hc_inj hab)
          simp only at heq
          have ha1 : a.val - 1 < k := by omega
          have hb1 : b.val - 1 < k := by omega
          -- Since (j0 + (a-1)) % k = (j0 + (b-1)) % k and a-1, b-1 < k, we get a-1 = b-1
          have hmod_eq : a.val - 1 = b.val - 1 := by
            have h1 : (j0.val + (a.val - 1)) % k =
                if j0.val + (a.val - 1) < k then j0.val + (a.val - 1) else j0.val + (a.val - 1) - k := by
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have h2 : (j0.val + (b.val - 1)) % k =
                if j0.val + (b.val - 1) < k then j0.val + (b.val - 1) else j0.val + (b.val - 1) - k := by
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [h1, h2] at heq
            split_ifs at heq <;> omega
          exact Fin.ext (by omega)
      · intro i hi
        dsimp only [g]
        have hne : i.val + 1 ≠ 0 := by omega
        by_cases hi0 : i.val = 0
        · simp only [hi0, Nat.zero_add, one_ne_zero, ↓reduceDIte]
          convert hx_adj using 2
          apply Fin.ext
          dsimp only
          rw [Nat.add_zero, Nat.mod_eq_of_lt j0.isLt]
        · simp only [hi0, hne, ↓reduceDIte]
          have hstep := hc_adj ⟨(j0.val + (i.val - 1)) % k, Nat.mod_lt _ (by omega)⟩
          convert hstep using 2
          apply Fin.ext
          dsimp only
          rw [Nat.mod_add_mod]
          congr 1
          omega
    have hle := hmax (k + 1) g hg
    omega
  subst hk_eq
  have hc_bij : Function.Bijective c := (Fintype.bijective_iff_injective_and_card c).mpr ⟨hc_inj, by simp⟩
  exact ⟨c, hc_bij, hc_adj⟩

end DiracHamiltonian
