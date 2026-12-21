import Mathlib

/-!
# Schur's Lemma (1905), Semisimple Modules, Jacobson Density (1945), & Wedderburn–Artin Theorem (1907/1927)

A 100%-from-scratch Lean 4 + Mathlib formalization of noncommutative semisimple ring and module
structure theory (without using Mathlib's `IsSemisimpleModule` / `IsSimpleModule` / Wedderburn API):

1. **Simple Modules & Schur's Lemma (1905)** (`schur_lemma_hom`, `schur_lemma_hom_zero_of_not_iso`,
   `schurDivisionRing`): Every nonzero `R`-linear homomorphism between simple modules is an
   isomorphism; `End_R(M)` of any simple module is a division ring.
2. **Semisimple Modules — Full 3-Way Equivalence via Zorn's Lemma** (`semisimple_tfae`,
   `isComplemented_submodule`, `isComplemented_quotient`, `isSumOfSimple_pi`): Every submodule
   has a direct-sum complement ↔ sum of simple submodules ↔ internal direct sum of simple
   submodules; closure under submodules, quotients, and finite products.
3. **Jacobson Density Theorem (1945)** (`jacobson_density_theorem`): For any simple left `R`-module
   `M`, any bi-endomorphism `T : M →+ M` commuting with `End_R(M)`, and any finite tuple
   `v : Fin k → M`, there exists `r : R` with `∀ i, r • v i = T (v i)`.
4. **Wedderburn–Artin Ring Structure Theorem (1907 / 1927)** (`semisimple_ring_finite_direct_sum`,
   `wedderburn_artin_structure`, `wedderburn_simple_ring`): Every left-semisimple ring `R`
   decomposes into a finite direct sum of minimal left ideals and is ring-isomorphic to a finite
   direct product `∏ a : Fin m, Matrix (Fin (n a)) (Fin (n a)) (D a)` of matrix rings over division
   rings `D a` with `n a ≥ 1`; simple semisimple rings are isomorphic to a single `Matrix (Fin n) (Fin n) D`.
-/

universe u v

namespace ArtinWedderburnStructure

/-! ## Section 1: Simple Modules & Schur's Lemma (1905) -/

/-- Self-contained definition: `M` is a simple `R`-module iff nontrivial with no proper nonzero submodules. -/
def IsSimpleMod (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  Nontrivial M ∧ ∀ N : Submodule R M, N = ⊥ ∨ N = ⊤

/-- Self-contained definition: `S ≤ M` is a simple submodule iff nonzero with no proper nonzero submodules. -/
def IsSimpleSub {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) : Prop :=
  S ≠ ⊥ ∧ ∀ N : Submodule R M, N ≤ S → N = ⊥ ∨ N = S

lemma isSimpleSub_iff_isSimpleMod {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) : IsSimpleSub S ↔ IsSimpleMod R S := by
  constructor
  · rintro ⟨hne, hmin⟩
    have hnt : Nontrivial S := by
      rw [nontrivial_iff]
      by_contra h
      push Not at h
      apply hne
      ext x
      simp only [Submodule.mem_bot]
      exact ⟨fun hx => congrArg Subtype.val (h ⟨x, hx⟩ 0), fun hx => hx ▸ S.zero_mem⟩
    refine ⟨hnt, fun N => ?_⟩
    rcases hmin (N.map S.subtype) (Submodule.map_subtype_le S N) with hbot | htop
    · left
      ext ⟨x, hx⟩
      simp only [Submodule.mem_bot]
      constructor
      · intro hxN
        have hmem : x ∈ N.map S.subtype := ⟨⟨x, hx⟩, hxN, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact Subtype.ext hmem
      · intro hx0; rw [hx0]; exact N.zero_mem
    · right
      ext ⟨x, hx⟩
      simp only [Submodule.mem_top, iff_true]
      have hmem : x ∈ N.map S.subtype := htop.symm ▸ hx
      rcases hmem with ⟨⟨y, hy⟩, hyN, hyx⟩
      have : (⟨y, hy⟩ : S) = ⟨x, hx⟩ := Subtype.ext hyx
      rwa [← this]
  · rintro ⟨hnt, hmin⟩
    have hne : S ≠ ⊥ := by
      intro hbot
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := hnt.exists_pair_ne
      rw [hbot, Submodule.mem_bot] at hx hy
      exact hxy (Subtype.ext (hx.trans hy.symm))
    refine ⟨hne, fun N hNS => ?_⟩
    rcases hmin (N.comap S.subtype) with hbot | htop
    · left
      ext x
      simp only [Submodule.mem_bot]
      constructor
      · intro hxN
        have hmem : (⟨x, hNS hxN⟩ : S) ∈ N.comap S.subtype := hxN
        rw [hbot, Submodule.mem_bot] at hmem
        exact congrArg Subtype.val hmem
      · intro hx0; rw [hx0]; exact N.zero_mem
    · right
      apply le_antisymm hNS
      intro x hxS
      have hmem : (⟨x, hxS⟩ : S) ∈ N.comap S.subtype := htop.symm ▸ trivial
      exact hmem

/-- **Schur's Lemma (1905), Homomorphism Form**:
    Every nonzero `R`-linear map between simple `R`-modules is bijective. -/
theorem schur_lemma_hom {R : Type u} {M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hM : IsSimpleMod R M) (hN : IsSimpleMod R N)
    (f : M →ₗ[R] N) (hf : f ≠ 0) : Function.Bijective f := by
  have hker : LinearMap.ker f = ⊥ := by
    rcases hM.2 (LinearMap.ker f) with hbot | htop
    · exact hbot
    · exfalso; apply hf; ext x
      have hx : x ∈ LinearMap.ker f := htop.symm ▸ trivial
      exact hx
  have hrange : LinearMap.range f = ⊤ := by
    rcases hN.2 (LinearMap.range f) with hbot | htop
    · exfalso; apply hf; ext x
      have hx : f x ∈ LinearMap.range f := ⟨x, rfl⟩
      rw [hbot, Submodule.mem_bot] at hx
      exact hx
    · exact htop
  exact ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩

/-- **Schur's Lemma (1905), Orthogonality Form**:
    If `M, N` are non-isomorphic simple `R`-modules, then `Hom_R(M, N) = 0`. -/
theorem schur_lemma_hom_zero_of_not_iso {R : Type u} {M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hM : IsSimpleMod R M) (hN : IsSimpleMod R N)
    (hno : IsEmpty (M ≃ₗ[R] N)) (f : M →ₗ[R] N) : f = 0 := by
  by_contra hf
  exact hno.false (LinearEquiv.ofBijective f (schur_lemma_hom hM hN f hf))

/-- **Schur's Lemma (1905), Division-Ring Form**:
    The endomorphism ring `Module.End R M` of any simple `R`-module `M` is a division ring. -/
@[instance_reducible]
noncomputable def schurDivisionRing {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (hM : IsSimpleMod R M) :
    DivisionRing (Module.End R M) := by
  classical
  let invEnd : Module.End R M → Module.End R M := fun f =>
    if hf : f = 0 then 0
    else (LinearEquiv.ofBijective f (schur_lemma_hom hM hM f hf)).symm.toLinearMap
  have hinv_zero : invEnd 0 = 0 := dite_eq_left rfl
  have hmul_inv : ∀ f : Module.End R M, f ≠ 0 → f * invEnd f = 1 := fun f hf => by
    dsimp only [invEnd]
    rw [dite_eq_right hf]
    ext x
    exact (LinearEquiv.ofBijective f (schur_lemma_hom hM hM f hf)).apply_symm_apply x
  have hpair : ∃ x y : Module.End R M, x ≠ y := by
    refine ⟨1, 0, fun h => ?_⟩
    obtain ⟨a, b, hab⟩ := hM.1.exists_pair_ne
    have h1 : ∀ m : M, m = 0 := fun m => by
      have hm := congrArg (fun g : Module.End R M => g m) h
      simpa using hm
    exact hab ((h1 a).trans (h1 b).symm)
  exact
    { (inferInstance : Ring (Module.End R M)) with
      inv := invEnd
      inv_zero := hinv_zero
      mul_inv_cancel := hmul_inv
      exists_pair_ne := hpair
      nnqsmul := _
      qsmul := _ }

/-! ## Section 2: Semisimple Modules — 3-Way Equivalence via Zorn's Lemma -/

/-- Every submodule of `M` has a direct-sum complement. -/
def IsComplementedMod (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ N : Submodule R M, ∃ K : Submodule R M, N ⊓ K = ⊥ ∧ N ⊔ K = ⊤

/-- `M` is the sum (`sSup`) of all its simple submodules. -/
def IsSumOfSimple (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  sSup {S : Submodule R M | IsSimpleSub S} = ⊤

/-- `M` is an internal direct sum of a family of simple submodules. -/
def IsDirectSumOfSimple (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∃ (ι : Type v) (S : ι → Submodule R M),
    (∀ i, IsSimpleSub (S i)) ∧ iSupIndep S ∧ ⨆ i, S i = ⊤

private lemma mem_sSup_iff_exists_finset {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (J : Set (Submodule R M)) (x : M) :
    x ∈ sSup J ↔ ∃ F : Finset (Submodule R M), (↑F : Set (Submodule R M)) ⊆ J ∧ x ∈ F.sup id := by
  constructor
  · intro hx
    -- Show `{y | ∃ F ⊆ J, y ∈ F.sup id}` is a submodule containing every `S ∈ J`!
    let W : Submodule R M :=
      { carrier := {y | ∃ F : Finset (Submodule R M), (↑F : Set (Submodule R M)) ⊆ J ∧ y ∈ F.sup id}
        zero_mem' := ⟨∅, by simp, Submodule.zero_mem _⟩
        add_mem' := by
          rintro a b ⟨F₁, hF₁, ha⟩ ⟨F₂, hF₂, hb⟩
          classical
          refine ⟨F₁ ∪ F₂, by rw [Finset.coe_union]; exact Set.union_subset hF₁ hF₂, ?_⟩
          have h1 : F₁.sup id ≤ (F₁ ∪ F₂).sup id := Finset.sup_mono Finset.subset_union_left
          have h2 : F₂.sup id ≤ (F₁ ∪ F₂).sup id := Finset.sup_mono Finset.subset_union_right
          exact Submodule.add_mem _ (h1 ha) (h2 hb)
        smul_mem' := by
          rintro r a ⟨F, hF, ha⟩
          exact ⟨F, hF, Submodule.smul_mem _ r ha⟩ }
    have hle : sSup J ≤ W := sSup_le fun S hS y hy =>
      ⟨{S}, by simpa using hS, by simpa using hy⟩
    exact hle hx
  · rintro ⟨F, hF, hx⟩
    have hle : F.sup id ≤ sSup J := Finset.sup_le fun S hS => le_sSup (hF hS)
    exact hle hx

private lemma exists_mem_chain_of_finset_subset {α : Type*} {C : Set (Set α)}
    (hC : IsChain (· ⊆ ·) C) (hCne : C.Nonempty) {F : Finset α}
    (hF : (↑F : Set α) ⊆ ⋃₀ C) : ∃ J ∈ C, (↑F : Set α) ⊆ J := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨J, hJ⟩ := hCne
    exact ⟨J, hJ, by simp⟩
  | insert a s _ ih =>
    have ha : a ∈ ⋃₀ C := hF (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
    obtain ⟨J₁, hJ₁C, haJ₁⟩ := Set.mem_sUnion.mp ha
    have hs : (↑s : Set α) ⊆ ⋃₀ C := fun x hx =>
      hF (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
    obtain ⟨J₂, hJ₂C, hsJ₂⟩ := ih hs
    rcases hC.total hJ₁C hJ₂C with h12 | h21
    · refine ⟨J₂, hJ₂C, ?_⟩
      rw [Finset.coe_insert]
      exact Set.insert_subset (h12 haJ₁) hsJ₂
    · refine ⟨J₁, hJ₁C, ?_⟩
      rw [Finset.coe_insert]
      exact Set.insert_subset haJ₁ (hsJ₂.trans h21)

/-- Core Zorn Complement & Independent Basis Theorem:
    In any module that is a sum of simple submodules, every submodule `N` admits an independent
    set `J` of simple submodules complementing `N` (`N ⊓ sSup J = ⊥`, `N ⊔ sSup J = ⊤`). -/
theorem exists_indep_simple_complement {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (hM : IsSumOfSimple R M) (N : Submodule R M) :
    ∃ J : Set (Submodule R M),
      (∀ S ∈ J, IsSimpleSub S) ∧
      N ⊓ sSup J = ⊥ ∧
      N ⊔ sSup J = ⊤ ∧
      ∀ S ∈ J, S ⊓ sSup (J \ {S}) = ⊥ := by
  let P : Set (Submodule R M) → Prop := fun J =>
    (∀ S ∈ J, IsSimpleSub S) ∧
    N ⊓ sSup J = ⊥ ∧
    ∀ S ∈ J, S ⊓ (N ⊔ sSup (J \ {S})) = ⊥
  have hchain : ∀ C ⊆ {J | P J}, IsChain (· ⊆ ·) C → ∃ ub ∈ {J | P J}, ∀ J ∈ C, J ⊆ ub := by
    intro C hCP hC
    by_cases hCne : C.Nonempty
    · refine ⟨⋃₀ C, ?_, fun J hJ => Set.subset_sUnion_of_mem hJ⟩
      refine ⟨?_, ?_, ?_⟩
      · intro S hS
        obtain ⟨J, hJC, hSJ⟩ := Set.mem_sUnion.mp hS
        exact (hCP hJC).1 S hSJ
      · rw [eq_bot_iff]
        intro x ⟨hxN, hxU⟩
        obtain ⟨F, hFU, hxF⟩ := (mem_sSup_iff_exists_finset _ x).mp hxU
        obtain ⟨J, hJC, hFJ⟩ := exists_mem_chain_of_finset_subset hC hCne hFU
        have hxJ : x ∈ sSup J := (mem_sSup_iff_exists_finset J x).mpr ⟨F, hFJ, hxF⟩
        have hmem : x ∈ N ⊓ sSup J := ⟨hxN, hxJ⟩
        rw [(hCP hJC).2.1] at hmem
        exact hmem
      · intro S hSU
        obtain ⟨J₀, hJ₀C, hSJ₀⟩ := Set.mem_sUnion.mp hSU
        rw [eq_bot_iff]
        intro x ⟨hxS, hxNU⟩
        have hxNU' : x ∈ N ⊔ sSup (⋃₀ C \ {S}) := hxNU
        rw [Submodule.mem_sup] at hxNU'
        rcases hxNU' with ⟨n, hnN, y, hyU, rfl⟩
        obtain ⟨F, hFU, hyF⟩ := (mem_sSup_iff_exists_finset _ y).mp hyU
        have hFU' : (↑F : Set (Submodule R M)) ⊆ ⋃₀ C := fun T hT => (hFU hT).1
        obtain ⟨J₁, hJ₁C, hFJ₁⟩ := exists_mem_chain_of_finset_subset hC hCne hFU'
        -- Pick the larger of `J₀` and `J₁` in the chain `C`!
        have hexJ : ∃ J ∈ C, S ∈ J ∧ (↑F : Set (Submodule R M)) ⊆ J := by
          rcases hC.total hJ₀C hJ₁C with h01 | h10
          · exact ⟨J₁, hJ₁C, h01 hSJ₀, hFJ₁⟩
          · exact ⟨J₀, hJ₀C, hSJ₀, hFJ₁.trans h10⟩
        obtain ⟨J, hJC, hSJ, hFJ⟩ := hexJ
        have hFJ' : (↑F : Set (Submodule R M)) ⊆ J \ {S} := fun T hT =>
          ⟨hFJ hT, (hFU hT).2⟩
        have hyJ : y ∈ sSup (J \ {S}) := (mem_sSup_iff_exists_finset _ y).mpr ⟨F, hFJ', hyF⟩
        have hmem : n + y ∈ S ⊓ (N ⊔ sSup (J \ {S})) :=
          ⟨hxS, Submodule.mem_sup.mpr ⟨n, hnN, y, hyJ, rfl⟩⟩
        rw [(hCP hJC).2.2 S hSJ] at hmem
        exact hmem
    · refine ⟨∅, ⟨fun _ h => h.elim, by simp, fun _ h => h.elim⟩, fun J hJ => (hCne ⟨J, hJ⟩).elim⟩
  obtain ⟨J, hJP, hJmax⟩ := zorn_subset {J | P J} hchain
  have htop : N ⊔ sSup J = ⊤ := by
    rw [eq_top_iff, ← hM]
    refine sSup_le fun T hT => ?_
    by_contra hnot
    have hT_disj : T ⊓ (N ⊔ sSup J) = ⊥ := by
      rcases hT.2 (T ⊓ (N ⊔ sSup J)) inf_le_left with hbot | hEq
      · exact hbot
      · exfalso; exact hnot (hEq ▸ inf_le_right)
    have hT_not_mem : T ∉ J := fun hTJ => hnot (le_trans (le_sSup hTJ) le_sup_right)
    have hP_ins : P (insert T J) := by
      refine ⟨?_, ?_, ?_⟩
      · intro S hS
        rcases Set.mem_insert_iff.mp hS with rfl | hSJ
        · exact hT
        · exact hJP.1 S hSJ
      · rw [eq_bot_iff]
        intro x ⟨hxN, hxIns⟩
        have hxIns' : x ∈ T ⊔ sSup J := by rwa [sSup_insert] at hxIns
        rw [Submodule.mem_sup] at hxIns'
        rcases hxIns' with ⟨t, htT, u, huJ, htu⟩
        have ht_in : t ∈ T ⊓ (N ⊔ sSup J) :=
          ⟨htT, Submodule.mem_sup.mpr ⟨x, hxN, -u, Submodule.neg_mem _ huJ, by
            rw [← htu]; abel⟩⟩
        rw [hT_disj, Submodule.mem_bot] at ht_in
        have hxu : x = u := by rw [← htu, ht_in, zero_add]
        have hxNJ : x ∈ N ⊓ sSup J := ⟨hxN, hxu ▸ huJ⟩
        rw [hJP.2.1] at hxNJ
        exact hxNJ
      · intro S hS
        rcases Set.mem_insert_iff.mp hS with hST | hSJ
        · subst hST
          have hdiff : insert S J \ {S} = J := Set.insert_sdiff_self_of_notMem hT_not_mem
          rw [hdiff]
          exact hT_disj
        · have hneST : S ≠ T := fun h => hT_not_mem (h ▸ hSJ)
          have hdiff : insert T J \ {S} = insert T (J \ {S}) := by
            ext U; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
            exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inl (fun h => Or.inr ⟨h, h2⟩),
              fun h => h.elim (fun hUT => ⟨Or.inl hUT, fun hUS => hneST (hUS.symm.trans hUT)⟩)
                (fun ⟨hUJ, hUS⟩ => ⟨Or.inr hUJ, hUS⟩)⟩
          rw [hdiff, sSup_insert, eq_bot_iff]
          intro x ⟨hxS, hxRHS⟩
          have hxRHS' : x ∈ N ⊔ (T ⊔ sSup (J \ {S})) := hxRHS
          rw [Submodule.mem_sup] at hxRHS'
          rcases hxRHS' with ⟨n, hnN, w, hw, rfl⟩
          rw [Submodule.mem_sup] at hw
          rcases hw with ⟨t, htT, u, hu, rfl⟩
          have huJ : u ∈ sSup J := (show sSup (J \ {S}) ≤ sSup J from sSup_le_sSup Set.sdiff_subset) hu
          have hxJ : n + (t + u) ∈ sSup J := (show S ≤ sSup J from le_sSup hSJ) hxS
          have ht_in : t ∈ T ⊓ (N ⊔ sSup J) :=
            ⟨htT, Submodule.mem_sup.mpr ⟨-n, Submodule.neg_mem _ hnN,
              (n + (t + u)) - u, Submodule.sub_mem _ hxJ huJ, by abel⟩⟩
          rw [hT_disj, Submodule.mem_bot] at ht_in
          rw [ht_in, zero_add] at hxS ⊢
          have hmem : n + u ∈ S ⊓ (N ⊔ sSup (J \ {S})) :=
            ⟨hxS, Submodule.mem_sup.mpr ⟨n, hnN, u, hu, rfl⟩⟩
          rw [hJP.2.2 S hSJ] at hmem
          exact hmem
    exact hT_not_mem (hJmax hP_ins (Set.subset_insert T J) (Set.mem_insert T J))
  refine ⟨J, hJP.1, hJP.2.1, htop, fun S hSJ => ?_⟩
  exact eq_bot_iff.mpr (le_trans (inf_le_inf_left S le_sup_right) (le_of_eq (hJP.2.2 S hSJ)))

/-- Every submodule of a complemented module is complemented (via the modular law). -/
theorem isComplemented_submodule {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (hM : IsComplementedMod R M) (K : Submodule R M) :
    IsComplementedMod R K := by
  intro N
  obtain ⟨C, hdisj, hsup⟩ := hM (N.map K.subtype)
  refine ⟨C.comap K.subtype, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro ⟨x, hxK⟩ ⟨hxN, hxC⟩
    have hmem : x ∈ N.map K.subtype ⊓ C := ⟨⟨⟨x, hxK⟩, hxN, rfl⟩, hxC⟩
    rw [hdisj, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  · rw [eq_top_iff]
    intro ⟨x, hxK⟩ _
    have hx : x ∈ N.map K.subtype ⊔ C := hsup.symm ▸ trivial
    rw [Submodule.mem_sup] at hx
    rcases hx with ⟨y, ⟨⟨y', hy'K⟩, hy'N, rfl⟩, c, hcC, hxyc⟩
    have hcK : c ∈ K := by
      have : c = x - y' := eq_sub_of_add_eq' hxyc
      rw [this]; exact K.sub_mem hxK hy'K
    exact Submodule.mem_sup.mpr ⟨⟨y', hy'K⟩, hy'N, ⟨c, hcK⟩, hcC, Subtype.ext hxyc⟩

/-- Every nonzero submodule of a complemented module contains a simple submodule. -/
lemma exists_simple_le_of_complemented {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (hM : IsComplementedMod R M)
    {K : Submodule R M} (hK : K ≠ ⊥) : ∃ S : Submodule R M, IsSimpleSub S ∧ S ≤ K := by
  have hx_ex : ∃ x ∈ K, x ≠ 0 := by
    by_contra hall; push Not at hall
    apply hK; ext x; simp only [Submodule.mem_bot]
    exact ⟨fun hx => hall x hx, fun hx => hx ▸ K.zero_mem⟩
  obtain ⟨x, hxK, hx0⟩ := hx_ex
  let Rx : Submodule R M := Submodule.span R {x}
  have hRxK : Rx ≤ K := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxK)
  have hxRx : x ∈ Rx := Submodule.subset_span (Set.mem_singleton x)
  let 𝒜 : Set (Submodule R M) := {L | L ≤ Rx ∧ x ∉ L}
  have hchain : ∀ C ⊆ 𝒜, IsChain (· ≤ ·) C → ∃ ub ∈ 𝒜, ∀ L ∈ C, L ≤ ub := by
    intro C hCA hC
    by_cases hCne : C.Nonempty
    · refine ⟨sSup C, ⟨sSup_le fun L hLC => (hCA hLC).1, ?_⟩, fun L hLC => le_sSup hLC⟩
      intro hxC
      obtain ⟨F, hFC, hxF⟩ := (mem_sSup_iff_exists_finset C x).mp hxC
      have hexL : ∃ L ∈ C, F.sup id ≤ L := by
        classical
        clear hxF hxC
        induction F using Finset.induction_on with
        | empty =>
          obtain ⟨L, hLC⟩ := hCne
          exact ⟨L, hLC, by simp⟩
        | insert A s _ ih =>
          have hAC : A ∈ C := hFC (Finset.mem_coe.mpr (Finset.mem_insert_self A s))
          have hsC : (↑s : Set (Submodule R M)) ⊆ C := fun B hB =>
            hFC (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hB)))
          obtain ⟨L, hLC, hsL⟩ := ih hsC
          rcases hC.total hAC hLC with hAL | hLA
          · exact ⟨L, hLC, Finset.sup_le fun B hB => by
              rcases Finset.mem_insert.mp hB with rfl | hBs
              · exact hAL
              · exact le_trans (Finset.le_sup (f := id) hBs) hsL⟩
          · exact ⟨A, hAC, Finset.sup_le fun B hB => by
              rcases Finset.mem_insert.mp hB with rfl | hBs
              · exact le_rfl
              · exact le_trans (Finset.le_sup (f := id) hBs) (le_trans hsL hLA)⟩
      obtain ⟨L, hLC, hFL⟩ := hexL
      exact (hCA hLC).2 (hFL hxF)
    · refine ⟨(⊥ : Submodule R M), ⟨bot_le, fun hxbot => by rw [Submodule.mem_bot] at hxbot; exact hx0 hxbot⟩,
        fun L hLC => (hCne ⟨L, hLC⟩).elim⟩
  obtain ⟨L, hLmax⟩ := zorn_le₀ 𝒜 hchain
  have hLRx : L ≤ Rx := hLmax.prop.1
  have hxL : x ∉ L := hLmax.prop.2
  obtain ⟨C, hdisj, hsup⟩ := hM L
  let S : Submodule R M := Rx ⊓ C
  have hSL : L ⊓ S = ⊥ := eq_bot_iff.mpr (le_trans (inf_le_inf_left L inf_le_right) (le_of_eq hdisj))
  have hLS : L ⊔ S = Rx := by
    apply le_antisymm (sup_le hLRx inf_le_left)
    intro y hyRx
    have hy : y ∈ L ⊔ C := hsup.symm ▸ trivial
    rw [Submodule.mem_sup] at hy
    rcases hy with ⟨l, hlL, c, hcC, rfl⟩
    have hcRx : c ∈ Rx := by
      have : c = (l + c) - l := by abel
      rw [this]; exact Rx.sub_mem hyRx (hLRx hlL)
    exact Submodule.mem_sup.mpr ⟨l, hlL, c, ⟨hcRx, hcC⟩, rfl⟩
  have hS_simple : IsSimpleSub S := by
    refine ⟨?_, fun T hTS => ?_⟩
    · intro hS0; rw [hS0, sup_bot_eq] at hLS; exact hxL (hLS.symm ▸ hxRx)
    · by_cases hT0 : T = ⊥
      · exact Or.inl hT0
      · right
        have hLT_le : L ⊔ T ≤ Rx := sup_le hLRx (le_trans hTS inf_le_left)
        have hLT_not_le : ¬ L ⊔ T ≤ L := by
          intro hle
          apply hT0
          rw [eq_bot_iff]
          intro y hyT
          have hyL : y ∈ L := hle ((show T ≤ L ⊔ T from le_sup_right) hyT)
          have hmem : y ∈ L ⊓ S := ⟨hyL, hTS hyT⟩
          rw [hSL] at hmem
          exact hmem
        have hxLT : x ∈ L ⊔ T := by
          by_contra hxnot
          exact hLT_not_le (hLmax.le_of_ge ⟨hLT_le, hxnot⟩ le_sup_left)
        have hLT_eq : L ⊔ T = Rx :=
          le_antisymm hLT_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxLT))
        apply le_antisymm hTS
        intro y hyS
        have hy : y ∈ L ⊔ T := hLT_eq.symm ▸ ((show S ≤ Rx from inf_le_left) hyS)
        rw [Submodule.mem_sup] at hy
        rcases hy with ⟨l, hlL, t, htT, hlt⟩
        have hlS : l ∈ S := by
          have : l = y - t := eq_sub_of_add_eq hlt
          rw [this]; exact S.sub_mem hyS (hTS htT)
        have hl0 : l = 0 := by
          have hm : l ∈ L ⊓ S := ⟨hlL, hlS⟩
          rw [hSL, Submodule.mem_bot] at hm
          exact hm
        rw [hl0, zero_add] at hlt
        rwa [← hlt]
  exact ⟨S, hS_simple, le_trans inf_le_left hRxK⟩

/-- **Three-Way Classical Equivalence for Semisimple Modules (100% from scratch)**:
    Every submodule is complemented ↔ sum of simple submodules ↔ internal direct sum of simples. -/
theorem semisimple_tfae (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] :
    (IsComplementedMod R M ↔ IsSumOfSimple R M) ∧
    (IsSumOfSimple R M ↔ IsDirectSumOfSimple R M) := by
  have h12 : IsComplementedMod R M → IsSumOfSimple R M := by
    intro hM
    let W := sSup {S : Submodule R M | IsSimpleSub S}
    obtain ⟨C, hdisj, hsup⟩ := hM W
    have hC0 : C = ⊥ := by
      by_contra hCne
      obtain ⟨S, hS_simp, hSC⟩ := exists_simple_le_of_complemented hM hCne
      have hSW : S ≤ W := le_sSup hS_simp
      have hSbot : S ≤ ⊥ := hdisj ▸ le_inf hSW hSC
      exact hS_simp.1 (le_bot_iff.mp hSbot)
    rw [hC0, sup_bot_eq] at hsup
    exact hsup
  have h21 : IsSumOfSimple R M → IsComplementedMod R M := by
    intro hM N
    obtain ⟨J, _, hdisj, hsup, _⟩ := exists_indep_simple_complement hM N
    exact ⟨sSup J, hdisj, hsup⟩
  have h23 : IsSumOfSimple R M → IsDirectSumOfSimple R M := by
    intro hM
    obtain ⟨J, hJsimp, _, hsup, hindep⟩ := exists_indep_simple_complement hM ⊥
    rw [bot_sup_eq] at hsup
    refine ⟨{S : Submodule R M // S ∈ J}, fun s => s.1, fun s => hJsimp s.1 s.2, ?_, ?_⟩
    · intro s
      have hle : (⨆ t ≠ s, t.1) ≤ sSup (J \ {s.1}) :=
        iSup₂_le fun t hts => le_sSup ⟨t.2, fun heq => hts (Subtype.ext heq)⟩
      exact disjoint_iff.mpr (eq_bot_iff.mpr (le_trans (inf_le_inf_left s.1 hle) (le_of_eq (hindep s.1 s.2))))
    · rw [← hsup]
      exact le_antisymm (iSup_le fun s => le_sSup s.2)
        (sSup_le fun S hSJ => le_iSup (fun s : {T // T ∈ J} => s.1) ⟨S, hSJ⟩)
  have h32 : IsDirectSumOfSimple R M → IsSumOfSimple R M := by
    rintro ⟨ι, S, hSsimp, _, hsup⟩
    exact eq_top_iff.mpr (hsup ▸ iSup_le fun i => le_sSup (hSsimp i))
  exact ⟨⟨h12, h21⟩, ⟨h23, h32⟩⟩

/-- Every quotient of a semisimple module is semisimple. -/
theorem isComplemented_quotient {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (hM : IsComplementedMod R M) (N : Submodule R M) :
    IsComplementedMod R (M ⧸ N) := by
  obtain ⟨K, hdisj, hsup⟩ := hM N
  have hbij : Function.Bijective ((Submodule.mkQ N).comp K.subtype) := by
    constructor
    · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hsub : a - b ∈ N := (Submodule.Quotient.eq N).mp hab
      have hmem : a - b ∈ N ⊓ K := ⟨hsub, K.sub_mem ha hb⟩
      rw [hdisj, Submodule.mem_bot] at hmem
      exact Subtype.ext (sub_eq_zero.mp hmem)
    · intro q
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective N q
      have hx : x ∈ N ⊔ K := hsup.symm ▸ trivial
      rw [Submodule.mem_sup] at hx
      rcases hx with ⟨n, hnN, k, hkK, rfl⟩
      refine ⟨⟨k, hkK⟩, ?_⟩
      change Submodule.Quotient.mk k = Submodule.Quotient.mk (n + k)
      rw [Submodule.Quotient.eq]
      have : k - (n + k) = -n := by abel
      rw [this]; exact N.neg_mem hnN
  let e : K ≃ₗ[R] (M ⧸ N) := LinearEquiv.ofBijective ((Submodule.mkQ N).comp K.subtype) hbij
  have hK := isComplemented_submodule hM K
  intro Q
  obtain ⟨C, hCdisj, hCsup⟩ := hK (Q.comap e.toLinearMap)
  refine ⟨C.map e.toLinearMap, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro y ⟨hyQ, hyC⟩
    rcases hyC with ⟨c, hcC, rfl⟩
    have hcmem : c ∈ Q.comap e.toLinearMap ⊓ C := ⟨hyQ, hcC⟩
    rw [hCdisj, Submodule.mem_bot] at hcmem
    simp [hcmem]
  · rw [eq_top_iff]
    intro y _
    have hmem : e.symm y ∈ Q.comap e.toLinearMap ⊔ C := hCsup.symm ▸ trivial
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨a, haQ, c, hcC, hac⟩
    have hy_eq : e a + e c = y := by rw [← map_add, hac, e.apply_symm_apply]
    exact Submodule.mem_sup.mpr ⟨e a, haQ, e c, ⟨c, hcC, rfl⟩, hy_eq⟩

/-- A finite product of simple `R`-modules is semisimple. -/
theorem isComplemented_fin_pi_simple {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (hM : IsSimpleMod R M) (k : ℕ) :
    IsComplementedMod R (Fin k → M) := by
  rw [(semisimple_tfae R (Fin k → M)).1]
  unfold IsSumOfSimple
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ i : Fin k, LinearMap.single R (fun _ : Fin k => M) i (v i) := by
    ext j
    simp [Finset.sum_apply, LinearMap.single_apply]
  rw [hv]
  refine Submodule.sum_mem _ fun i _ => ?_
  let Si : Submodule R (Fin k → M) := LinearMap.range (LinearMap.single R (fun _ : Fin k => M) i)
  have hSi_simple : IsSimpleSub Si := by
    have hinj : Function.Injective (LinearMap.single R (fun _ : Fin k => M) i) := fun a b h => by
      have := congrFun h i; simpa [LinearMap.single_apply] using this
    let e : M ≃ₗ[R] Si := LinearEquiv.ofInjective (LinearMap.single R (fun _ : Fin k => M) i) hinj
    rw [isSimpleSub_iff_isSimpleMod]
    refine ⟨e.toEquiv.nontrivial_congr.mp hM.1, fun N => ?_⟩
    rcases hM.2 (N.comap e.toLinearMap) with hbot | htop
    · left; ext y; simp only [Submodule.mem_bot]
      constructor
      · intro hyN
        have : e.symm y ∈ N.comap e.toLinearMap := by simpa [e.apply_symm_apply] using hyN
        rw [hbot, Submodule.mem_bot] at this
        have := congrArg e this; simpa using this
      · intro h0; rw [h0]; exact N.zero_mem
    · right; ext y; simp only [Submodule.mem_top, iff_true]
      have : e.symm y ∈ N.comap e.toLinearMap := htop.symm ▸ trivial
      simpa [e.apply_symm_apply] using this
  exact (show Si ≤ sSup {S : Submodule R (Fin k → M) | IsSimpleSub S} from le_sSup hSi_simple) ⟨v i, rfl⟩

/-! ## Section 3: The Jacobson Density Theorem (1945) -/

/-- **Jacobson Density Theorem (1945)** (proved 100% from scratch via semisimplicity of `M^k`):
    Let `M` be a simple left `R`-module and let `T : M →+ M` be any additive bi-endomorphism
    commuting with `End_R(M)` (`∀ e : End_R(M), ∀ x, T (e x) = e (T x)`).
    Then for every finite tuple `v : Fin k → M`, there exists `r : R` such that
    `∀ i : Fin k, r • v i = T (v i)`. -/
theorem jacobson_density_theorem {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (hM : IsSimpleMod R M)
    (T : M →+ M) (hT : ∀ (e : Module.End R M) (x : M), T (e x) = e (T x))
    (k : ℕ) (v : Fin k → M) :
    ∃ r : R, ∀ i : Fin k, r • v i = T (v i) := by
  let N : Submodule R (Fin k → M) := Submodule.span R {v}
  obtain ⟨K, hdisj, hsup⟩ := isComplemented_fin_pi_simple hM k N
  -- Construct the `R`-linear projection `π : (Fin k → M) →ₗ[R] (Fin k → M)` onto `N` along `K`!
  have hdecomp : ∀ w : Fin k → M, ∃! p : N × K, (p.1 : Fin k → M) + (p.2 : Fin k → M) = w := by
    intro w
    have hw : w ∈ N ⊔ K := hsup.symm ▸ trivial
    rw [Submodule.mem_sup] at hw
    rcases hw with ⟨n, hn, c, hc, rfl⟩
    refine ⟨(⟨n, hn⟩, ⟨c, hc⟩), rfl, ?_⟩
    rintro ⟨⟨n', hn'⟩, ⟨c', hc'⟩⟩ heq
    have hdiff : n' - n ∈ N ⊓ K := ⟨N.sub_mem hn' hn, by
      have h1 : n' + c' = n + c := heq
      have : n' - n = c - c' := sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm c n]; exact h1)
      rw [this]; exact K.sub_mem hc hc'⟩
    rw [hdisj, Submodule.mem_bot] at hdiff
    have hn_eq : n' = n := sub_eq_zero.mp hdiff
    have hc_eq : c' = c := by
      have h1 : n' + c' = n + c := heq
      rw [hn_eq] at h1
      exact add_left_cancel h1
    exact Prod.ext (Subtype.ext hn_eq) (Subtype.ext hc_eq)
  classical
  let projFn : (Fin k → M) → (Fin k → M) := fun w => ((hdecomp w).choose.1 : Fin k → M)
  have hproj_mem : ∀ w, projFn w ∈ N := fun w => (hdecomp w).choose.1.2
  have hproj_sub : ∀ w, w - projFn w ∈ K := fun w => by
    have hsum := (hdecomp w).choose_spec.1
    have : w - projFn w = ((hdecomp w).choose.2 : Fin k → M) := (eq_sub_of_add_eq' hsum).symm
    rw [this]; exact (hdecomp w).choose.2.2
  have hproj_char : ∀ (w n : Fin k → M), n ∈ N → w - n ∈ K → projFn w = n := fun w n hn hwn => by
    have huniq := (hdecomp w).choose_spec.2 (⟨n, hn⟩, ⟨w - n, hwn⟩) (by simp)
    exact congrArg (fun p : N × K => (p.1 : Fin k → M)) huniq.symm
  let π : Module.End R (Fin k → M) :=
    { toFun := projFn
      map_add' := fun x y => hproj_char (x + y) (projFn x + projFn y)
        (N.add_mem (hproj_mem x) (hproj_mem y))
        (by
          have : (x + y) - (projFn x + projFn y) = (x - projFn x) + (y - projFn y) := by abel
          rw [this]; exact K.add_mem (hproj_sub x) (hproj_sub y))
      map_smul' := fun r x => hproj_char (r • x) (r • projFn x)
        (N.smul_mem r (hproj_mem x))
        (by
          have : r • x - r • projFn x = r • (x - projFn x) := (smul_sub r x (projFn x)).symm
          rw [this]; exact K.smul_mem r (hproj_sub x)) }
  have hπ_v : π v = v := hproj_char v v (Submodule.subset_span (Set.mem_singleton v)) (by simp)
  -- Express `(π w) i = ∑ j, e_{i, j} (w j)` with `e_{i, j} ∈ End_R(M)`!
  let eMat : Fin k → Fin k → Module.End R M := fun i j =>
    (LinearMap.proj i).comp (π.comp (LinearMap.single R (fun _ : Fin k => M) j))
  have hπ_coord : ∀ (w : Fin k → M) (i : Fin k), (π w) i = ∑ j : Fin k, eMat i j (w j) := by
    intro w i
    have hw : w = ∑ j : Fin k, LinearMap.single R (fun _ : Fin k => M) j (w j) := by
      ext l; simp [Finset.sum_apply, LinearMap.single_apply]
    conv_lhs => rw [hw, map_sum]
    simp [Finset.sum_apply, eMat]
  -- `T ∘ v = π (T ∘ v) ∈ N = R • v` because `T` commutes with every `eMat i j`!
  have hTv_eq : (fun i => T (v i)) = π (fun i => T (v i)) := by
    ext i
    conv_lhs => rw [← hπ_v, hπ_coord v i]
    rw [map_sum, hπ_coord (fun j => T (v j)) i]
    exact Finset.sum_congr rfl fun j _ => hT (eMat i j) (v j)
  have hTv_mem : (fun i => T (v i)) ∈ N := by
    rw [hTv_eq]; exact hproj_mem _
  rw [Submodule.mem_span_singleton] at hTv_mem
  obtain ⟨r, hr⟩ := hTv_mem
  exact ⟨r, fun i => congrFun hr i⟩

/-! ## Section 4: Finite Decomposition of Semisimple Rings & Matrix Endomorphism Isomorphisms -/

/-- A ring `R` is (left) semisimple iff `R` is complemented as a left `R`-module. -/
def IsSemisimpleRing (R : Type u) [Ring R] : Prop :=
  IsComplementedMod R R

/-- **Finite Direct-Sum Decomposition of Semisimple Rings**:
    Every left-semisimple ring `R` decomposes into a FINITE internal direct sum of minimal left ideals
    (finiteness follows automatically from `1 ∈ ⊤`). -/
theorem semisimple_ring_finite_direct_sum (R : Type u) [Ring R] (hR : IsSemisimpleRing R) :
    ∃ (N : ℕ) (L : Fin N → Submodule R R),
      (∀ i, IsSimpleSub (L i)) ∧ iSupIndep L ∧ ⨆ i, L i = ⊤ := by
  classical
  have hsum : IsSumOfSimple R R := (semisimple_tfae R R).1.mp hR
  obtain ⟨J, hJsimp, _, hsup, hindep⟩ := exists_indep_simple_complement hsum ⊥
  rw [bot_sup_eq] at hsup
  have h1 : (1 : R) ∈ sSup J := hsup.symm ▸ trivial
  obtain ⟨F, hFJ, h1F⟩ := (mem_sSup_iff_exists_finset J 1).mp h1
  let e : Fin F.card ≃ {S : Submodule R R // S ∈ F} := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let L : Fin F.card → Submodule R R := fun i => (e i).1
  refine ⟨F.card, L, fun i => hJsimp (L i) (hFJ (e i).2), ?_, ?_⟩
  · intro i
    have hle : (⨆ j ≠ i, L j) ≤ sSup (J \ {L i}) :=
      iSup₂_le fun j hji => le_sSup ⟨hFJ (e j).2, fun heq => hji (e.injective (Subtype.ext heq))⟩
    exact disjoint_iff.mpr (eq_bot_iff.mpr (le_trans (inf_le_inf_left (L i) hle)
      (le_of_eq (hindep (L i) (hFJ (e i).2)))))
  · rw [eq_top_iff]
    intro r _
    have h1_in : (1 : R) ∈ ⨆ i, L i := by
      have hFle : F.sup id ≤ ⨆ i, L i := Finset.sup_le fun S hSF => by
        have hEq : L (e.symm ⟨S, hSF⟩) = S := by simp [L]
        rw [← hEq]
        exact le_iSup L _
      exact hFle h1F
    simpa using Submodule.smul_mem (⨆ i, L i) r h1_in

/-- Canonical `R`-linear isomorphism from a finite internal direct sum to an external product. -/
noncomputable def linearEquiv_of_iSupIndep_fin {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] {N : ℕ} (L : Fin N → Submodule R M)
    (hindep : iSupIndep L) (hsup : ⨆ i, L i = ⊤) :
    (∀ i : Fin N, L i) ≃ₗ[R] M := by
  let φ : (∀ i : Fin N, L i) →ₗ[R] M :=
    { toFun := fun f => ∑ i : Fin N, (f i : M)
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun r f => by simp [Finset.smul_sum] }
  have hbij : Function.Bijective φ := by
    constructor
    · intro f g hfg
      have hzero : ∑ i : Fin N, ((f i - g i : L i) : M) = 0 := by
        simp only [Submodule.coe_sub, Finset.sum_sub_distrib, sub_eq_zero]
        exact hfg
      funext i
      apply sub_eq_zero.mp
      have hi_mem : ((f i - g i : L i) : M) ∈ L i := (f i - g i).2
      have hrest : ((f i - g i : L i) : M) = -(∑ j ∈ Finset.univ.erase i, ((f j - g j : L j) : M)) := by
        have hadd := Finset.add_sum_erase Finset.univ (fun j => ((f j - g j : L j) : M)) (Finset.mem_univ i)
        rw [hzero] at hadd
        exact eq_neg_of_add_eq_zero_left hadd
      have hrest_mem : ((f i - g i : L i) : M) ∈ ⨆ j ≠ i, L j := by
        rw [hrest]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        exact le_iSup₂ (f := fun j (_ : j ≠ i) => L j) j hji (f j - g j).2
      have hbot : ((f i - g i : L i) : M) ∈ L i ⊓ (⨆ j ≠ i, L j) := ⟨hi_mem, hrest_mem⟩
      rw [disjoint_iff.mp (hindep i), Submodule.mem_bot] at hbot
      exact Subtype.ext hbot
    · intro x
      have hx : x ∈ ⨆ i, L i := hsup.symm ▸ trivial
      -- Induction over `Finset.univ` showing `⨆ i, L i ≤ LinearMap.range φ`!
      have hle : (⨆ i, L i) ≤ LinearMap.range φ := iSup_le fun i y hy => by
        classical
        refine ⟨fun j => if h : j = i then ⟨y, h ▸ hy⟩ else 0, ?_⟩
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      exact hle hx
  exact LinearEquiv.ofBijective φ hbij

/-- Explicit ring isomorphism `End_R(Fin k → M) ≃+* Matrix (Fin k) (Fin k) (End_R M)`. -/
noncomputable def endPiMatrixEquiv {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (k : ℕ) :
    Module.End R (Fin k → M) ≃+* Matrix (Fin k) (Fin k) (Module.End R M) :=
  let toMat : Module.End R (Fin k → M) → Matrix (Fin k) (Fin k) (Module.End R M) :=
    fun φ i j => (LinearMap.proj i).comp (φ.comp (LinearMap.single R (fun _ : Fin k => M) j))
  { toFun := toMat
    invFun := fun A =>
      { toFun := fun v i => ∑ j : Fin k, A i j (v j)
        map_add' := fun u v => by ext i; simp [Finset.sum_add_distrib]
        map_smul' := fun r v => by ext i; simp [Finset.smul_sum] }
    left_inv := fun φ => by
      apply LinearMap.ext; intro v; funext i
      change (∑ j : Fin k, (φ (LinearMap.single R (fun _ : Fin k => M) j (v j))) i) = (φ v) i
      have hv : v = ∑ j : Fin k, LinearMap.single R (fun _ : Fin k => M) j (v j) := by
        ext l; simp [Finset.sum_apply, LinearMap.single_apply]
      conv_rhs => rw [hv, map_sum]
      simp [Finset.sum_apply]
    right_inv := fun A => by
      apply Matrix.ext; intro i j; apply LinearMap.ext; intro m
      change (∑ l : Fin k, A i l (LinearMap.single R (fun _ : Fin k => M) j m l)) = A i j m
      rw [Finset.sum_eq_single j]
      · simp [LinearMap.single_apply]
      · intro l _ hlj; simp [LinearMap.single_apply, hlj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    map_mul' := fun φ ψ => by
      apply Matrix.ext; intro i j; apply LinearMap.ext; intro m
      rw [Matrix.mul_apply, LinearMap.sum_apply]
      let w := ψ (LinearMap.single R (fun _ : Fin k => M) j m)
      have hw : w = ∑ l : Fin k, LinearMap.single R (fun _ : Fin k => M) l (w l) := by
        ext t; simp [Finset.sum_apply, LinearMap.single_apply]
      change (φ w) i = ∑ l : Fin k, (φ (LinearMap.single R (fun _ : Fin k => M) l (w l))) i
      conv_lhs => rw [hw, map_sum]
      simp [Finset.sum_apply]
    map_add' := fun φ ψ => by apply Matrix.ext; intro i j; apply LinearMap.ext; intro m; rfl }

/-- Schur-orthogonality ring isomorphism:
    if `Hom_R(A a, A b) = 0` for all `a ≠ b`, then `End_R(∏ a, A a) ≃+* ∏ a, End_R(A a)`. -/
noncomputable def endProdOrthEquiv {R : Type u} {m : ℕ} (A : Fin m → Type v) [Ring R]
    [∀ a, AddCommGroup (A a)] [∀ a, Module R (A a)]
    (horth : ∀ a b : Fin m, a ≠ b → ∀ f : A a →ₗ[R] A b, f = 0) :
    Module.End R (∀ a : Fin m, A a) ≃+* (∀ a : Fin m, Module.End R (A a)) :=
  { toFun := fun φ a => (LinearMap.proj a).comp (φ.comp (LinearMap.single R A a))
    invFun := fun f =>
      { toFun := fun v a => f a (v a)
        map_add' := fun u v => by ext a; simp
        map_smul' := fun r v => by ext a; simp }
    left_inv := fun φ => by
      apply LinearMap.ext; intro v; funext a
      have hv : v = ∑ b : Fin m, LinearMap.single R A b (v b) := by
        ext c; simp [Finset.sum_apply, LinearMap.single_apply]
      conv_rhs => rw [hv, map_sum]
      rw [Finset.sum_apply, Finset.sum_eq_single a]
      · rfl
      · intro b _ hba
        have h0 := horth b a hba ((LinearMap.proj a).comp (φ.comp (LinearMap.single R A b)))
        exact congrArg (fun g : A b →ₗ[R] A a => g (v b)) h0
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    right_inv := fun f => by
      funext a; apply LinearMap.ext; intro x
      change f a (LinearMap.single R A a x a) = f a x
      simp [LinearMap.single_apply]
    map_mul' := fun φ ψ => by
      funext a; apply LinearMap.ext; intro x
      let w := ψ (LinearMap.single R A a x)
      have hw : w = LinearMap.single R A a (w a) := by
        ext b
        by_cases hba : b = a
        · subst hba; simp [LinearMap.single_apply]
        · simp only [LinearMap.single_apply, Pi.single_eq_of_ne hba]
          have h0 := horth a b (Ne.symm hba) ((LinearMap.proj b).comp (ψ.comp (LinearMap.single R A a)))
          exact congrArg (fun g : A a →ₗ[R] A b => g x) h0
      change (φ w) a = (φ (LinearMap.single R A a (w a))) a
      rw [← hw]
    map_add' := fun φ ψ => by funext a; apply LinearMap.ext; intro x; rfl }

/-- Left-regular representation opposite isomorphism: `R ≃+* (End_R R)ᵐᵒᵖ`. -/
def ringEquivEndOp (R : Type u) [Ring R] : R ≃+* (Module.End R R)ᵐᵒᵖ :=
  { toFun := fun r => MulOpposite.op
      { toFun := fun x => x * r
        map_add' := fun x y => add_mul x y r
        map_smul' := fun a x => by simp [smul_eq_mul, mul_assoc] }
    invFun := fun φ => (MulOpposite.unop φ) 1
    left_inv := fun r => by simp
    right_inv := fun φ => by
      apply MulOpposite.unop_injective
      apply LinearMap.ext; intro x
      change x * (MulOpposite.unop φ) 1 = (MulOpposite.unop φ) x
      have hx : x = x • (1 : R) := by simp
      conv_rhs => rw [hx, map_smul]
      simp [smul_eq_mul]
    map_mul' := fun r s => by
      apply MulOpposite.unop_injective
      apply LinearMap.ext; intro x
      change x * (r * s) = (x * r) * s
      exact (mul_assoc x r s).symm
    map_add' := fun r s => by
      apply MulOpposite.unop_injective
      apply LinearMap.ext; intro x
      change x * (r + s) = x * r + x * s
      exact mul_add x r s }

/-- Transpose ring isomorphism `(Matrix (Fin k) (Fin k) A)ᵐᵒᵖ ≃+* Matrix (Fin k) (Fin k) Aᵐᵒᵖ`. -/
def matrixMulOppositeEquiv (A : Type u) [Ring A] (k : ℕ) :
    (Matrix (Fin k) (Fin k) A)ᵐᵒᵖ ≃+* Matrix (Fin k) (Fin k) Aᵐᵒᵖ :=
  { toFun := fun M i j => MulOpposite.op ((MulOpposite.unop M) j i)
    invFun := fun M => MulOpposite.op (fun i j => MulOpposite.unop (M j i))
    left_inv := fun M => by
      apply MulOpposite.unop_injective; ext i j; rfl
    right_inv := fun M => by ext i j; rfl
    map_mul' := fun M N => by
      ext i j
      change MulOpposite.op (((MulOpposite.unop N) * (MulOpposite.unop M)) j i) =
        ∑ l : Fin k, MulOpposite.op ((MulOpposite.unop M) l i) * MulOpposite.op ((MulOpposite.unop N) j l)
      rw [Matrix.mul_apply, ← MulOpposite.opAddEquiv_apply, map_sum]
      exact Finset.sum_congr rfl fun l _ => by simp [MulOpposite.op_mul]
    map_add' := fun M N => by
      ext i j
      change MulOpposite.op (((MulOpposite.unop M) + (MulOpposite.unop N)) j i) =
        MulOpposite.op ((MulOpposite.unop M) j i) + MulOpposite.op ((MulOpposite.unop N) j i)
      simp [MulOpposite.op_add] }

/-- Opposite of a product of rings is the product of opposites. -/
def piMulOppositeEquiv {ι : Type*} (B : ι → Type u) [∀ i, Ring (B i)] :
    (∀ i, B i)ᵐᵒᵖ ≃+* (∀ i, (B i)ᵐᵒᵖ) :=
  { toFun := fun x i => MulOpposite.op ((MulOpposite.unop x) i)
    invFun := fun f => MulOpposite.op (fun i => MulOpposite.unop (f i))
    left_inv := fun x => by apply MulOpposite.unop_injective; ext i; rfl
    right_inv := fun f => by ext i; rfl
    map_mul' := fun x y => by ext i; simp [MulOpposite.op_mul]
    map_add' := fun x y => by ext i; simp [MulOpposite.op_add] }

/-- Conjugating endomorphism rings along an `R`-linear equivalence. -/
def endCongr {R : Type u} {M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : Module.End R M ≃+* Module.End R N :=
  { toFun := fun φ => (e.toLinearMap.comp φ).comp e.symm.toLinearMap
    invFun := fun ψ => (e.symm.toLinearMap.comp ψ).comp e.toLinearMap
    left_inv := fun φ => by ext x; simp
    right_inv := fun ψ => by ext y; simp
    map_mul' := fun φ ψ => by ext y; simp
    map_add' := fun φ ψ => by ext y; simp }

/-- Lift a ring isomorphism to opposite rings. -/
def ringEquivOp {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B) : Aᵐᵒᵖ ≃+* Bᵐᵒᵖ :=
  { toFun := fun x => MulOpposite.op (e (MulOpposite.unop x))
    invFun := fun y => MulOpposite.op (e.symm (MulOpposite.unop y))
    left_inv := fun x => by simp
    right_inv := fun y => by simp
    map_mul' := fun x y => by simp [map_mul]
    map_add' := fun x y => by simp [map_add] }

/-! ## Section 5: The Wedderburn–Artin Ring Structure Theorem (1907 / 1927) -/

/-- **Wedderburn–Artin Ring Structure Theorem (1907 / 1927)** (proved 100% from scratch):
    Every left-semisimple ring `R` is ring-isomorphic to a finite direct product of matrix rings
    `∏ a : Fin m, Matrix (Fin (n a)) (Fin (n a)) (D a)` over division rings `D a` with `1 ≤ n a`. -/
theorem wedderburn_artin_structure (R : Type u) [Ring R] (hR : IsSemisimpleRing R) :
    ∃ (m : ℕ) (n : Fin m → ℕ) (D : Fin m → Type u) (_ : ∀ a, DivisionRing (D a)),
      (∀ a, 1 ≤ n a) ∧
      Nonempty (R ≃+* (∀ a : Fin m, Matrix (Fin (n a)) (Fin (n a)) (D a))) := by
  classical
  obtain ⟨N, L, hLsimp, hindep, hsup⟩ := semisimple_ring_finite_direct_sum R hR
  -- Define isomorphism equivalence relation on `Fin N`: `i ~ j ↔ Nonempty (L i ≃ₗ[R] L j)`!
  let isoRel : Setoid (Fin N) :=
    { r := fun i j => Nonempty (L i ≃ₗ[R] L j)
      iseqv :=
        { refl := fun i => ⟨LinearEquiv.refl R (L i)⟩
          symm := fun ⟨e⟩ => ⟨e.symm⟩
          trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ } }
  let Q := Quotient isoRel
  let m : ℕ := Fintype.card Q
  let eQ : Fin m ≃ Q := (Fintype.equivFin Q).symm
  -- Pick one representative `rep a : Fin N` in each isomorphism class `eQ a`!
  let rep : Fin m → Fin N := fun a => Quotient.out (eQ a)
  have hrep_cls : ∀ a : Fin m, Quotient.mk isoRel (rep a) = eQ a := fun a => Quotient.out_eq (eQ a)
  let fiber : Fin m → Finset (Fin N) := fun a => Finset.univ.filter (fun i => Quotient.mk isoRel i = eQ a)
  let n : Fin m → ℕ := fun a => (fiber a).card
  have hn_pos : ∀ a : Fin m, 1 ≤ n a := fun a => by
    have hmem : rep a ∈ fiber a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep_cls a⟩
    exact Finset.card_pos.mpr ⟨rep a, hmem⟩
  let eFib : ∀ a : Fin m, Fin (n a) ≃ {i : Fin N // i ∈ fiber a} := fun a =>
    (Fintype.equivFinOfCardEq (Fintype.card_coe (fiber a))).symm
  -- Isomorphisms between each `L i` and its class representative `L (rep a)`!
  have hiso_rep : ∀ (a : Fin m) (j : Fin (n a)), Nonempty (L (eFib a j).1 ≃ₗ[R] L (rep a)) := fun a j => by
    have hmem : Quotient.mk isoRel (eFib a j).1 = eQ a := (Finset.mem_filter.mp (eFib a j).2).2
    have heq : Quotient.mk isoRel (eFib a j).1 = Quotient.mk isoRel (rep a) := hmem.trans (hrep_cls a).symm
    exact Quotient.exact heq
  let isoElem : ∀ (a : Fin m) (j : Fin (n a)), L (eFib a j).1 ≃ₗ[R] L (rep a) := fun a j =>
    (hiso_rep a j).some
  -- Partition equivalence `(Σ a, Fin (n a)) ≃ Fin N`!
  let ePart : (Σ a : Fin m, Fin (n a)) ≃ Fin N :=
    { toFun := fun p => (eFib p.1 p.2).1
      invFun := fun i =>
        let a := eQ.symm (Quotient.mk isoRel i)
        have hi : i ∈ fiber a := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [a]⟩
        ⟨a, (eFib a).symm ⟨i, hi⟩⟩
      left_inv := fun ⟨a, j⟩ => by
        dsimp only
        have hmem : Quotient.mk isoRel (eFib a j).1 = eQ a := (Finset.mem_filter.mp (eFib a j).2).2
        have ha : eQ.symm (Quotient.mk isoRel (eFib a j).1) = a := by rw [hmem, eQ.symm_apply_apply]
        have haux : ∀ (a₁ a₂ : Fin m) (h : a₂ = a₁) (k : Fin (n a₁)) (hk : (eFib a₁ k).1 ∈ fiber a₂),
            (⟨a₂, (eFib a₂).symm ⟨(eFib a₁ k).1, hk⟩⟩ : Σ a, Fin (n a)) = ⟨a₁, k⟩ := by
          rintro a₁ _ rfl k _; simp
        exact haux a (eQ.symm (Quotient.mk isoRel (eFib a j).1)) ha j _
      right_inv := fun i => by simp }
  -- Assemble `R ≃ₗ[R] ∀ a : Fin m, (Fin (n a) → L (rep a))`!
  let eR_prod : R ≃ₗ[R] (∀ i : Fin N, L i) := (linearEquiv_of_iSupIndep_fin L hindep hsup).symm
  let eProd_group : (∀ i : Fin N, L i) ≃ₗ[R] (∀ a : Fin m, Fin (n a) → L (rep a)) :=
    { toFun := fun f a j => isoElem a j (f (eFib a j).1)
      invFun := fun g i =>
        let p := ePart.symm i
        have hp : (eFib p.1 p.2).1 = i := ePart.apply_symm_apply i
        let y := (isoElem p.1 p.2).symm (g p.1 p.2)
        ⟨y.1, hp ▸ y.2⟩
      left_inv := fun f => by
        funext i
        apply Subtype.ext
        dsimp only
        have hp : (eFib (ePart.symm i).1 (ePart.symm i).2).1 = i := ePart.apply_symm_apply i
        generalize hpi : ePart.symm i = p at hp ⊢
        rcases p with ⟨a, j⟩
        dsimp only at hp ⊢
        subst hp
        simp
      right_inv := fun g => by
        funext a j
        dsimp only
        have haux : ∀ (p : Σ a : Fin m, Fin (n a)) (hp : (eFib p.1 p.2).1 = (eFib a j).1),
            p = ⟨a, j⟩ →
            (⟨((isoElem p.1 p.2).symm (g p.1 p.2)).1,
              hp ▸ ((isoElem p.1 p.2).symm (g p.1 p.2)).2⟩ : L (eFib a j).1) =
            (isoElem a j).symm (g a j) := by
          rintro _ _ rfl; rfl
        have hval := haux (ePart.symm (eFib a j).1) (ePart.apply_symm_apply (eFib a j).1)
          (ePart.symm_apply_apply ⟨a, j⟩)
        rw [hval, LinearEquiv.apply_symm_apply]
      map_add' := fun f₁ f₂ => by ext a j; simp
      map_smul' := fun r f => by ext a j; simp }
  let eR_group : R ≃ₗ[R] (∀ a : Fin m, Fin (n a) → L (rep a)) := eR_prod.trans eProd_group
  -- Schur orthogonality between distinct blocks `Fin (n a) → L (rep a)` and `Fin (n b) → L (rep b)`!
  have horth : ∀ a b : Fin m, a ≠ b →
      ∀ f : (Fin (n a) → L (rep a)) →ₗ[R] (Fin (n b) → L (rep b)), f = 0 := by
    intro a b hab f
    have hno : IsEmpty (L (rep a) ≃ₗ[R] L (rep b)) := ⟨fun e => by
      have heq : Quotient.mk isoRel (rep a) = Quotient.mk isoRel (rep b) := Quotient.sound ⟨e⟩
      rw [hrep_cls a, hrep_cls b] at heq
      exact hab (eQ.injective heq)⟩
    have hSa : IsSimpleMod R (L (rep a)) := (isSimpleSub_iff_isSimpleMod (L (rep a))).mp (hLsimp (rep a))
    have hSb : IsSimpleMod R (L (rep b)) := (isSimpleSub_iff_isSimpleMod (L (rep b))).mp (hLsimp (rep b))
    apply LinearMap.ext; intro v; funext j
    have hv : v = ∑ i : Fin (n a), LinearMap.single R (fun _ : Fin (n a) => L (rep a)) i (v i) := by
      ext l; simp [Finset.sum_apply, LinearMap.single_apply]
    rw [hv, map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 := schur_lemma_hom_zero_of_not_iso hSa hSb hno
      ((LinearMap.proj j).comp (f.comp (LinearMap.single R (fun _ : Fin (n a) => L (rep a)) i)))
    exact congrArg (fun g : L (rep a) →ₗ[R] L (rep b) => g (v i)) h0
  -- Division rings `D a = (End_R (L (rep a)))ᵐᵒᵖ`!
  let D : Fin m → Type u := fun a => (Module.End R (L (rep a)))ᵐᵒᵖ
  let hD : ∀ a, DivisionRing (D a) := fun a => by
    letI : DivisionRing (Module.End R (L (rep a))) :=
      schurDivisionRing ((isSimpleSub_iff_isSimpleMod (L (rep a))).mp (hLsimp (rep a)))
    exact inferInstance
  -- Chain the ring isomorphisms:
  -- `R ≃+* (End_R R)ᵐᵒᵖ ≃+* (End_R (∏ a, S_a^{n_a}))ᵐᵒᵖ ≃+* (∏ a, End_R(S_a^{n_a}))ᵐᵒᵖ`
  -- `  ≃+* ∏ a, (End_R(S_a^{n_a}))ᵐᵒᵖ ≃+* ∏ a, (Matrix (Fin (n a)) (Fin (n a)) (End_R S_a))ᵐᵒᵖ`
  -- `  ≃+* ∏ a, Matrix (Fin (n a)) (Fin (n a)) (D a)`!
  let step1 : R ≃+* (Module.End R R)ᵐᵒᵖ := ringEquivEndOp R
  let step2 : (Module.End R R)ᵐᵒᵖ ≃+* (Module.End R (∀ a : Fin m, Fin (n a) → L (rep a)))ᵐᵒᵖ :=
    ringEquivOp (endCongr eR_group)
  let step3 : (Module.End R (∀ a : Fin m, Fin (n a) → L (rep a)))ᵐᵒᵖ ≃+*
      (∀ a : Fin m, Module.End R (Fin (n a) → L (rep a)))ᵐᵒᵖ :=
    ringEquivOp (endProdOrthEquiv (fun a => Fin (n a) → L (rep a)) horth)
  let step4 : (∀ a : Fin m, Module.End R (Fin (n a) → L (rep a)))ᵐᵒᵖ ≃+*
      (∀ a : Fin m, (Module.End R (Fin (n a) → L (rep a)))ᵐᵒᵖ) :=
    piMulOppositeEquiv (fun a => Module.End R (Fin (n a) → L (rep a)))
  let step5 : (∀ a : Fin m, (Module.End R (Fin (n a) → L (rep a)))ᵐᵒᵖ) ≃+*
      (∀ a : Fin m, Matrix (Fin (n a)) (Fin (n a)) (D a)) :=
    RingEquiv.piCongrRight fun a =>
      (ringEquivOp (endPiMatrixEquiv (n a))).trans (matrixMulOppositeEquiv (Module.End R (L (rep a))) (n a))
  exact ⟨m, n, D, hD, hn_pos, ⟨((((step1.trans step2).trans step3).trans step4).trans step5)⟩⟩

/-- Self-contained two-sided ideal of a ring `R`. -/
structure TwoSidedIdeal' (R : Type u) [Ring R] where
  carrier : Set R
  zero_mem : (0 : R) ∈ carrier
  add_mem : ∀ {x y}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier
  neg_mem : ∀ {x}, x ∈ carrier → -x ∈ carrier
  mul_left_mem : ∀ (r : R) {x}, x ∈ carrier → r * x ∈ carrier
  mul_right_mem : ∀ {x} (r : R), x ∈ carrier → x * r ∈ carrier

/-- **Wedderburn's Simple Semisimple Ring Theorem (1907)**:
    If `R` is a nontrivial semisimple ring with no nontrivial proper two-sided ideals,
    then `R ≃+* Matrix (Fin n) (Fin n) D` for a single positive integer `n ≥ 1` and division ring `D`. -/
theorem wedderburn_simple_ring (R : Type u) [Ring R] [Nontrivial R]
    (hR : IsSemisimpleRing R)
    (hsimple : ∀ I : TwoSidedIdeal' R, I.carrier = {0} ∨ I.carrier = Set.univ) :
    ∃ (n : ℕ) (D : Type u) (_ : DivisionRing D),
      1 ≤ n ∧ Nonempty (R ≃+* Matrix (Fin n) (Fin n) D) := by
  obtain ⟨m, n, D, hD, hn_pos, ⟨e⟩⟩ := wedderburn_artin_structure R hR
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm_eq
    have h10 : (1 : R) = 0 := e.injective (by ext a; exact Fin.elim0 a)
    exact zero_ne_one h10.symm
  have hm_le : m ≤ 1 := by
    by_contra hmgt
    push Not at hmgt
    let a₀ : Fin m := ⟨0, hm_pos⟩
    let a₁ : Fin m := ⟨1, hmgt⟩
    have ha_ne : a₀ ≠ a₁ := fun h => by have := congrArg Fin.val h; simp [a₀, a₁] at this
    let I : TwoSidedIdeal' R :=
      { carrier := {r : R | (e r) a₀ = 0}
        zero_mem := by simp
        add_mem := fun {x y} hx hy => by
          change (e (x + y)) a₀ = 0
          rw [map_add, Pi.add_apply, hx, hy, add_zero]
        neg_mem := fun {x} hx => by
          change (e (-x)) a₀ = 0
          rw [map_neg, Pi.neg_apply, hx, neg_zero]
        mul_left_mem := fun r {x} hx => by
          change (e (r * x)) a₀ = 0
          rw [map_mul, Pi.mul_apply, hx, mul_zero]
        mul_right_mem := fun {x} r hx => by
          change (e (x * r)) a₀ = 0
          rw [map_mul, Pi.mul_apply, hx, zero_mul] }
    rcases hsimple I with hbot | htop
    · let xProd : ∀ a : Fin m, Matrix (Fin (n a)) (Fin (n a)) (D a) := fun a =>
        if a = a₁ then 1 else 0
      let x : R := e.symm xProd
      have hxI : x ∈ I.carrier := by
        change (e x) a₀ = 0
        simp [x, xProd, ha_ne]
      rw [hbot, Set.mem_singleton_iff] at hxI
      have h10 : (1 : Matrix (Fin (n a₁)) (Fin (n a₁)) (D a₁)) = 0 := by
        have h := congrArg (fun r => (e r) a₁) hxI
        simpa [x, xProd] using h
      have h := congrArg (fun M : Matrix (Fin (n a₁)) (Fin (n a₁)) (D a₁) => M ⟨0, hn_pos a₁⟩ ⟨0, hn_pos a₁⟩) h10
      simp at h
    · have h1I : (1 : R) ∈ I.carrier := htop.symm ▸ trivial
      have h10 : (1 : Matrix (Fin (n a₀)) (Fin (n a₀)) (D a₀)) = 0 := by
        simpa [I] using h1I
      have h := congrArg (fun M : Matrix (Fin (n a₀)) (Fin (n a₀)) (D a₀) => M ⟨0, hn_pos a₀⟩ ⟨0, hn_pos a₀⟩) h10
      simp at h
  have hm1 : m = 1 := le_antisymm hm_le hm_pos
  subst hm1
  let eEval : (∀ a : Fin 1, Matrix (Fin (n a)) (Fin (n a)) (D a)) ≃+*
      Matrix (Fin (n 0)) (Fin (n 0)) (D 0) :=
    { toFun := fun f => f 0
      invFun := fun M a => by rw [Fin.eq_zero a]; exact M
      left_inv := fun f => by
        funext a
        have ha : a = 0 := Fin.eq_zero a
        subst ha
        rfl
      right_inv := fun M => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨n 0, D 0, hD 0, hn_pos 0, ⟨e.trans eEval⟩⟩

end ArtinWedderburnStructure
