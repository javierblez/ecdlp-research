import Mathlib

/-!
# Konig's Bipartite Min-Vertex-Cover / Max-Matching Theorem (1931) & Ore Deficiency Duality

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `konig_weak_duality`: For every finite bipartite graph `G : Fin m → Finset (Fin n)`, every
   matching `M : Finset (Fin m × Fin n)` and every vertex cover `(L, R)` satisfy
   `M.card ≤ L.card + R.card`.
2. `konig_ore_matching_of_cover_bound`: If EVERY vertex cover `(L, R)` of `G` has size at least
   `τ` (`τ ≤ m`), then `G` admits a matching `M` of size at least `τ` (proved from scratch via
   Hall's Marriage Theorem on the augmented right-side `Fin n ⊕ Fin (m - τ)` with `m - τ` dummy vertices).
3. `konig_min_cover_eq_max_matching`: Full Konig's Theorem (1931) — for EVERY finite bipartite
   graph `G : Fin m → Finset (Fin n)` (for all `m, n : ℕ`), there exist a matching `M` and a
   vertex cover `(L, R)` with `M.card = L.card + R.card`, simultaneously maximizing matching size
   and minimizing vertex cover size.
-/

namespace KonigBipartiteMatching

open Finset

/-- `(L, R)` is a vertex cover of the bipartite graph `G : Fin m → Finset (Fin n)` iff every edge
    `(i, j)` (`j ∈ G i`) has either `i ∈ L` or `j ∈ R`. -/
def IsVertexCover {m n : ℕ} (G : Fin m → Finset (Fin n))
    (L : Finset (Fin m)) (R : Finset (Fin n)) : Prop :=
  ∀ i : Fin m, ∀ j ∈ G i, i ∈ L ∨ j ∈ R

/-- `M : Finset (Fin m × Fin n)` is a matching in `G` iff every `(i, j) ∈ M` is an edge `j ∈ G i`,
    and both projections `Prod.fst` and `Prod.snd` are injective on `M`. -/
def IsMatching {m n : ℕ} (G : Fin m → Finset (Fin n))
    (M : Finset (Fin m × Fin n)) : Prop :=
  (∀ e ∈ M, e.2 ∈ G e.1) ∧
  Set.InjOn Prod.fst (M : Set (Fin m × Fin n)) ∧
  Set.InjOn Prod.snd (M : Set (Fin m × Fin n))

/-- **Konig Weak Duality**:
    Every matching `M` and every vertex cover `(L, R)` of `G` satisfy `M.card ≤ L.card + R.card`. -/
theorem konig_weak_duality {m n : ℕ} (G : Fin m → Finset (Fin n))
    (M : Finset (Fin m × Fin n)) (hM : IsMatching G M)
    (L : Finset (Fin m)) (R : Finset (Fin n)) (hC : IsVertexCover G L R) :
    M.card ≤ L.card + R.card := by
  let ML := M.filter (fun e => e.1 ∈ L)
  let MR := M.filter (fun e => e.1 ∉ L)
  have hsplit : M.card = ML.card + MR.card := by
    have hdisj : Disjoint ML MR := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : ML ∪ MR = M := by
      ext e
      simp only [Finset.mem_union, ML, MR, Finset.mem_filter]
      tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have h1 : ML.card ≤ L.card := by
    have himg : ML.image Prod.fst ⊆ L := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨e, he, rfl⟩
      exact (Finset.mem_filter.mp he).2
    have hinj : Set.InjOn Prod.fst (ML : Set (Fin m × Fin n)) :=
      hM.2.1.mono (Finset.coe_subset.mpr (Finset.filter_subset _ M))
    calc
      ML.card = (ML.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ L.card := Finset.card_le_card himg
  have h2 : MR.card ≤ R.card := by
    have himg : MR.image Prod.snd ⊆ R := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨e, he, rfl⟩
      have heM : e ∈ M := (Finset.mem_filter.mp he).1
      have henotL : e.1 ∉ L := (Finset.mem_filter.mp he).2
      rcases hC e.1 e.2 (hM.1 e heM) with hL | hR
      · exact (henotL hL).elim
      · exact hR
    have hinj : Set.InjOn Prod.snd (MR : Set (Fin m × Fin n)) :=
      hM.2.2.mono (Finset.coe_subset.mpr (Finset.filter_subset _ M))
    calc
      MR.card = (MR.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ R.card := Finset.card_le_card himg
  omega

/-- **Konig / Ore Matching Existence via Hall's Marriage Theorem + Dummy Augmentation**:
    If every vertex cover `(L, R)` of `G : Fin m → Finset (Fin n)` has `τ ≤ L.card + R.card`
    (with `τ ≤ m`), then there exists a matching `M` of size `τ ≤ M.card`. -/
theorem konig_ore_matching_of_cover_bound {m n : ℕ} (G : Fin m → Finset (Fin n))
    (τ : ℕ) (hτ_le : τ ≤ m)
    (hcover : ∀ (L : Finset (Fin m)) (R : Finset (Fin n)), IsVertexCover G L R → τ ≤ L.card + R.card) :
    ∃ M : Finset (Fin m × Fin n), IsMatching G M ∧ τ ≤ M.card := by
  classical
  set d : ℕ := m - τ
  let G' : Fin m → Finset (Fin n ⊕ Fin d) := fun i =>
    (G i).map Function.Embedding.inl ∪ (Finset.univ : Finset (Fin d)).map Function.Embedding.inr
  have hHall : ∀ A : Finset (Fin m), A.card ≤ (A.biUnion G').card := by
    intro A
    by_cases hA : A.Nonempty
    · have hcovA : IsVertexCover G Aᶜ (A.biUnion G) := by
        intro i j hj
        by_cases hi : i ∈ A
        · exact Or.inr (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩)
        · exact Or.inl (Finset.mem_compl.mpr hi)
      have hτA : τ ≤ Aᶜ.card + (A.biUnion G).card := hcover Aᶜ (A.biUnion G) hcovA
      have hAc : A.card + Aᶜ.card = m := by
        have h1 := Finset.card_union_of_disjoint (disjoint_compl_right (a := A))
        rw [Finset.union_compl A, Finset.card_univ, Fintype.card_fin] at h1
        exact h1.symm
      have hbi_eq : A.biUnion G' =
          (A.biUnion G).map Function.Embedding.inl ∪
            (Finset.univ : Finset (Fin d)).map Function.Embedding.inr := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_map, G',
          Function.Embedding.inl_apply, Function.Embedding.inr_apply, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hiA, ⟨j, hjG, rfl⟩ | ⟨k, rfl⟩⟩
          · exact Or.inl ⟨j, ⟨i, hiA, hjG⟩, rfl⟩
          · exact Or.inr ⟨k, rfl⟩
        · rintro (⟨j, ⟨i, hiA, hjG⟩, rfl⟩ | ⟨k, rfl⟩)
          · exact ⟨i, hiA, Or.inl ⟨j, hjG, rfl⟩⟩
          · obtain ⟨i₀, hi₀⟩ := hA
            exact ⟨i₀, hi₀, Or.inr ⟨k, rfl⟩⟩
      have hdisj : Disjoint ((A.biUnion G).map Function.Embedding.inl)
          ((Finset.univ : Finset (Fin d)).map Function.Embedding.inr) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx1 with ⟨j, _, rfl⟩
        rcases Finset.mem_map.mp hx2 with ⟨k, _, h⟩
        simp at h
      have hcard_bi : (A.biUnion G').card = (A.biUnion G).card + d := by
        rw [hbi_eq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
          Finset.card_univ, Fintype.card_fin]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      subst hA
      simp
  obtain ⟨f', hf'_inj, hf'_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective G').mp hHall
  -- Real matched edges M = {(i, j) | f' i = Sum.inl j}
  let M : Finset (Fin m × Fin n) :=
    (Finset.univ : Finset (Fin m × Fin n)).filter (fun e => f' e.1 = Sum.inl e.2)
  let S : Finset (Fin m) := Finset.univ.filter (fun i => (f' i).isLeft)
  let T : Finset (Fin m) := Finset.univ.filter (fun i => (f' i).isRight)
  have hST_disj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro i hiS hiT
    have h1 := (Finset.mem_filter.mp hiS).2
    have h2 := (Finset.mem_filter.mp hiT).2
    cases h : f' i <;> simp [h] at h1 h2
  have hST_union : S ∪ T = Finset.univ := by
    ext i
    simp only [Finset.mem_union, S, T, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases f' i <;> simp
  have hST_card : S.card + T.card = m := by
    rw [← Finset.card_union_of_disjoint hST_disj, hST_union, Finset.card_univ, Fintype.card_fin]
  have hT_le_d : T.card ≤ d := by
    have himg_sub : T.image f' ⊆ (Finset.univ : Finset (Fin d)).map Function.Embedding.inr := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hiT, rfl⟩
      have hright := (Finset.mem_filter.mp hiT).2
      cases h : f' i with
      | inl j => simp [h] at hright
      | inr k => exact Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
    calc
      T.card = (T.image f').card := (Finset.card_image_of_injective T hf'_inj).symm
      _ ≤ ((Finset.univ : Finset (Fin d)).map Function.Embedding.inr).card := Finset.card_le_card himg_sub
      _ = d := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hM_eq_S : M.card = S.card := by
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      have hf := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hf]⟩
    · intro e₁ he₁ e₂ he₂ hfst
      have hf₁ := (Finset.mem_filter.mp he₁).2
      have hf₂ := (Finset.mem_filter.mp he₂).2
      rw [hfst] at hf₁
      have hsnd : e₁.2 = e₂.2 := Sum.inl.inj (hf₁.symm.trans hf₂)
      exact Prod.ext hfst hsnd
    · intro i hiS
      have hl := (Finset.mem_filter.mp hiS).2
      cases h : f' i with
      | inr _ => simp [h] at hl
      | inl j => exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  refine ⟨M, ⟨?_, ?_, ?_⟩, by omega⟩
  · intro e he
    have hf := (Finset.mem_filter.mp he).2
    have hmem := hf'_mem e.1
    dsimp only [G'] at hmem
    rw [hf] at hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rcases Finset.mem_map.mp h1 with ⟨j', hj', heq⟩
      exact (Sum.inl.inj heq) ▸ hj'
    · rcases Finset.mem_map.mp h2 with ⟨k, _, heq⟩
      simp at heq
  · intro e₁ he₁ e₂ he₂ hfst
    have hf₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2
    have hf₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2
    rw [hfst] at hf₁
    exact Prod.ext hfst (Sum.inl.inj (hf₁.symm.trans hf₂))
  · intro e₁ he₁ e₂ he₂ hsnd
    have hf₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2
    have hf₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2
    have hfst : e₁.1 = e₂.1 := hf'_inj (by rw [hf₁, hf₂, hsnd])
    exact Prod.ext hfst hsnd

/-- **Konig's Bipartite Min-Vertex-Cover / Max-Matching Theorem (1931)**:
    For every finite bipartite graph `G : Fin m → Finset (Fin n)`, there exist a matching `M`
    and a vertex cover `(L, R)` with `M.card = L.card + R.card`, simultaneously maximizing
    matching cardinality and minimizing vertex cover cardinality. -/
theorem konig_min_cover_eq_max_matching {m n : ℕ} (G : Fin m → Finset (Fin n)) :
    ∃ (M : Finset (Fin m × Fin n)) (L : Finset (Fin m)) (R : Finset (Fin n)),
      IsMatching G M ∧
      IsVertexCover G L R ∧
      M.card = L.card + R.card ∧
      (∀ M' : Finset (Fin m × Fin n), IsMatching G M' → M'.card ≤ M.card) ∧
      (∀ (L' : Finset (Fin m)) (R' : Finset (Fin n)), IsVertexCover G L' R' → L.card + R.card ≤ L'.card + R'.card) := by
  classical
  let covers : Finset (Finset (Fin m) × Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin m) × Finset (Fin n))).filter (fun p => IsVertexCover G p.1 p.2)
  have hcovers_ne : covers.Nonempty := by
    refine ⟨(Finset.univ, ∅), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro i _ _; exact Or.inl (Finset.mem_univ i)
  obtain ⟨⟨L, R⟩, hLR_mem, hLR_min⟩ :=
    Finset.exists_min_image covers (fun p => p.1.card + p.2.card) hcovers_ne
  have hLR_cov : IsVertexCover G L R := (Finset.mem_filter.mp hLR_mem).2
  have hmin : ∀ (L' : Finset (Fin m)) (R' : Finset (Fin n)),
      IsVertexCover G L' R' → L.card + R.card ≤ L'.card + R'.card := fun L' R' hC' =>
    hLR_min (L', R') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC'⟩)
  have hτ_le_m : L.card + R.card ≤ m := by
    have h := hmin Finset.univ ∅ (fun i _ _ => Or.inl (Finset.mem_univ i))
    simpa using h
  obtain ⟨M, hM, hge⟩ := konig_ore_matching_of_cover_bound G (L.card + R.card) hτ_le_m hmin
  have hle : M.card ≤ L.card + R.card := konig_weak_duality G M hM L R hLR_cov
  have heq : M.card = L.card + R.card := le_antisymm hle hge
  refine ⟨M, L, R, hM, hLR_cov, heq, ?_, hmin⟩
  intro M' hM'
  have := konig_weak_duality G M' hM' L R hLR_cov
  omega

end KonigBipartiteMatching
