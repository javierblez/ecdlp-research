import Mathlib

/-!
# Dilworth's Chain-Cover Duality Theorem (1950) via Galvin's Proof (1994)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `dilworth_weak_duality`: Every antichain `A` contained in a union of chains `C ∈ 𝒞`
   satisfies `A.card ≤ 𝒞.card` (since each chain intersects an antichain in at most 1 element).
2. `dilworth_finset_partition`: For any finite subset `S` of any partial order `(α, ≤)`,
   if every antichain `A ⊆ S` has `A.card ≤ w`, then `S` can be partitioned into at most `w`
   pairwise-disjoint chains (`𝒞.card ≤ w`, `∀ C ∈ 𝒞, C ⊆ S ∧ IsChain (· ≤ ·) (C : Set α)`,
   `(𝒞 : Set (Finset α)).PairwiseDisjoint id`, and `S = 𝒞.biUnion id`), proved via Galvin's
   (1994) inductive maximal-element argument.
3. `dilworth_poset_duality`: For every finite partial order `(α, ≤)`, the maximum cardinality of
   an antichain equals the minimum number of pairwise-disjoint chains partitioning `α`.
-/

namespace DilworthDuality

open Finset

/-- Predicate that every antichain contained in `S` has cardinality at most `w`. -/
def HasAntichainBound {α : Type*} [PartialOrder α] (S : Finset α) (w : ℕ) : Prop :=
  ∀ A : Finset α, A ⊆ S → IsAntichain (· ≤ ·) (A : Set α) → A.card ≤ w

private lemma card_inter_antichain_chain_le_one {α : Type*} [PartialOrder α] [DecidableEq α]
    {A C : Finset α} (hA : IsAntichain (· ≤ ·) (A : Set α)) (hC : IsChain (· ≤ ·) (C : Set α)) :
    (A ∩ C).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  rw [Finset.mem_inter] at hx hy
  by_contra hne
  rcases hC hx.2 hy.2 hne with hxy | hyx
  · exact hA hx.1 hy.1 hne hxy
  · exact hA hy.1 hx.1 (Ne.symm hne) hyx

/-- **Weak Duality (Dilworth lower bound)**:
    If an antichain `A` is covered by a finite collection of chains `𝒞`, then `A.card ≤ 𝒞.card`. -/
theorem dilworth_weak_duality {α : Type*} [PartialOrder α] [DecidableEq α]
    (A : Finset α) (𝒞 : Finset (Finset α))
    (hA : IsAntichain (· ≤ ·) (A : Set α))
    (h𝒞 : ∀ C ∈ 𝒞, IsChain (· ≤ ·) (C : Set α))
    (hcov : A ⊆ 𝒞.biUnion id) :
    A.card ≤ 𝒞.card := by
  have hsub : A ⊆ 𝒞.biUnion (fun C => A ∩ C) := by
    intro x hx
    have hx' := hcov hx
    rw [Finset.mem_biUnion] at hx' ⊢
    rcases hx' with ⟨C, hC, hxC⟩
    exact ⟨C, hC, Finset.mem_inter.mpr ⟨hx, hxC⟩⟩
  calc
    A.card ≤ (𝒞.biUnion (fun C => A ∩ C)).card := Finset.card_le_card hsub
    _ ≤ ∑ C ∈ 𝒞, (A ∩ C).card := Finset.card_biUnion_le
    _ ≤ ∑ _C ∈ 𝒞, 1 := Finset.sum_le_sum fun C hC =>
          card_inter_antichain_chain_le_one hA (h𝒞 C hC)
    _ = 𝒞.card := by simp

private lemma tight_antichain_hits_every_chain {α : Type*} [PartialOrder α] [DecidableEq α]
    {A : Finset α} {𝒞 : Finset (Finset α)}
    (hA : IsAntichain (· ≤ ·) (A : Set α))
    (h𝒞 : ∀ C ∈ 𝒞, IsChain (· ≤ ·) (C : Set α))
    (hcov : A ⊆ 𝒞.biUnion id)
    (heq : A.card = 𝒞.card) :
    ∀ C ∈ 𝒞, (A ∩ C).Nonempty := by
  intro C₀ hC₀
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hsub : A ⊆ 𝒞.biUnion (fun C => A ∩ C) := by
    intro x hx
    rcases Finset.mem_biUnion.mp (hcov hx) with ⟨C, hC, hxC⟩
    exact Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_inter.mpr ⟨hx, hxC⟩⟩
  have hle : A.card ≤ ∑ C ∈ 𝒞, (A ∩ C).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hsplit : ∑ C ∈ 𝒞, (A ∩ C).card =
      (A ∩ C₀).card + ∑ C ∈ 𝒞.erase C₀, (A ∩ C).card :=
    (Finset.add_sum_erase 𝒞 (fun C => (A ∩ C).card) hC₀).symm
  have herase : ∑ C ∈ 𝒞.erase C₀, (A ∩ C).card ≤ (𝒞.erase C₀).card := by
    calc
      ∑ C ∈ 𝒞.erase C₀, (A ∩ C).card ≤ ∑ _C ∈ 𝒞.erase C₀, 1 :=
        Finset.sum_le_sum fun C hC =>
          card_inter_antichain_chain_le_one hA (h𝒞 C (Finset.mem_of_mem_erase hC))
      _ = (𝒞.erase C₀).card := by simp
  have hcard_erase : (𝒞.erase C₀).card = 𝒞.card - 1 := Finset.card_erase_of_mem hC₀
  have hpos : 0 < 𝒞.card := Finset.card_pos.mpr ⟨C₀, hC₀⟩
  rw [hempty, Finset.card_empty, zero_add] at hsplit
  omega

private lemma exists_maximal_mem {α : Type*} [PartialOrder α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) :
    ∃ a ∈ S, ∀ y ∈ S, a ≤ y → y = a := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert x T hxT ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨m, hmT, hm_max⟩ := ih hT
      by_cases hmx : m ≤ x
      · refine ⟨x, Finset.mem_insert_self x T, fun y hy hxy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyT
        · rfl
        · have hmy : m ≤ y := le_trans hmx hxy
          have hym : y = m := hm_max y hyT hmy
          exact le_antisymm (hym ▸ hmx) hxy
      · refine ⟨m, Finset.mem_insert_of_mem hmT, fun y hy hmy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyT
        · exact (hmx hmy).elim
        · exact hm_max y hyT hmy
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      exact ⟨x, Finset.mem_singleton_self x, fun y hy _ => Finset.mem_singleton.mp hy⟩

private lemma exists_greatest_in_chain {α : Type*} [PartialOrder α] [DecidableEq α]
    (T : Finset α) (hT : T.Nonempty) (hchain : IsChain (· ≤ ·) (T : Set α)) :
    ∃ m ∈ T, ∀ y ∈ T, y ≤ m := by
  induction T using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hT).elim
  | @insert x U hxU ih =>
    by_cases hU : U.Nonempty
    · have hU_chain : IsChain (· ≤ ·) (U : Set α) :=
        hchain.mono (Finset.coe_subset.mpr (Finset.subset_insert x U))
      obtain ⟨m, hmU, hm_top⟩ := ih hU hU_chain
      have hxm_ne : x ≠ m := fun h => hxU (h ▸ hmU)
      rcases hchain (Finset.mem_coe.mpr (Finset.mem_insert_self x U))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hmU)) hxm_ne with hxm | hmx
      · refine ⟨m, Finset.mem_insert_of_mem hmU, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyU
        · exact hxm
        · exact hm_top y hyU
      · refine ⟨x, Finset.mem_insert_self x U, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyU
        · exact le_rfl
        · exact le_trans (hm_top y hyU) hmx
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      subst hU
      exact ⟨x, Finset.mem_singleton_self x, fun y hy => by
        rw [Finset.mem_singleton.mp hy]⟩

/-- **Dilworth's Theorem (1950) — Finite Subset Disjoint Chain Partition (Galvin's 1994 Proof)**:
    If every antichain `A ⊆ S` has `A.card ≤ w`, then `S` can be partitioned into at most `w`
    pairwise-disjoint chains. -/
theorem dilworth_finset_partition {α : Type*} [PartialOrder α] [DecidableEq α] :
    ∀ (n : ℕ) (S : Finset α) (w : ℕ), S.card = n → HasAntichainBound S w →
      ∃ 𝒞 : Finset (Finset α),
        𝒞.card ≤ w ∧
        (∀ C ∈ 𝒞, C ⊆ S) ∧
        (∀ C ∈ 𝒞, IsChain (· ≤ ·) (C : Set α)) ∧
        (𝒞 : Set (Finset α)).PairwiseDisjoint id ∧
        S = 𝒞.biUnion id := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S w hSn hbound
    classical
    by_cases hS : S.Nonempty
    · -- Since S is nonempty, w >= 1
      have hw_pos : 1 ≤ w := by
        obtain ⟨x₀, hx₀⟩ := hS
        have hsing : ({x₀} : Finset α) ⊆ S := Finset.singleton_subset_iff.mpr hx₀
        have hanti : IsAntichain (· ≤ ·) (({x₀} : Finset α) : Set α) := by
          simp [IsAntichain]
        have h1 := hbound {x₀} hsing hanti
        simpa using h1
      -- Pick a maximal element a ∈ S
      obtain ⟨a, haS, ha_max⟩ := exists_maximal_mem S hS
      let S' : Finset α := S.erase a
      have hS'_card : S'.card < n := by
        rw [← hSn]
        exact Finset.card_erase_lt_of_mem haS
      have hS'_sub : S' ⊆ S := Finset.erase_subset a S
      -- Case split on whether S' has antichain bound w - 1
      by_cases hred : HasAntichainBound S' (w - 1)
      · obtain ⟨𝒞', h𝒞'_card, h𝒞'_sub, h𝒞'_chain, h𝒞'_disj, h𝒞'_eq⟩ :=
          ih S'.card hS'_card S' (w - 1) rfl hred
        have ha_not_mem : ∀ C ∈ 𝒞', a ∉ C := fun C hC haC =>
          (Finset.notMem_erase a S) (h𝒞'_sub C hC haC)
        have hsing_not_in : ({a} : Finset α) ∉ 𝒞' := fun h =>
          ha_not_mem {a} h (Finset.mem_singleton_self a)
        refine ⟨insert {a} 𝒞', ?_, ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hsing_not_in]; omega
        · intro C hC
          rcases Finset.mem_insert.mp hC with rfl | hC'
          · exact Finset.singleton_subset_iff.mpr haS
          · exact Subset.trans (h𝒞'_sub C hC') hS'_sub
        · intro C hC
          rcases Finset.mem_insert.mp hC with rfl | hC'
          · simp [IsChain]
          · exact h𝒞'_chain C hC'
        · rw [Finset.coe_insert]
          refine Set.PairwiseDisjoint.insert h𝒞'_disj fun C hC _ => ?_
          simp only [id_eq, Finset.disjoint_singleton_left]
          exact ha_not_mem C hC
        · rw [Finset.biUnion_insert, id_eq, ← h𝒞'_eq]
          exact (Finset.insert_erase haS).symm
      · -- S' has an antichain A₀ of size w; apply IH to S' with bound w
        have hS'_bound : HasAntichainBound S' w := fun A hA hanti =>
          hbound A (Subset.trans hA hS'_sub) hanti
        obtain ⟨𝒞', h𝒞'_card, h𝒞'_sub, h𝒞'_chain, h𝒞'_disj, h𝒞'_eq⟩ :=
          ih S'.card hS'_card S' w rfl hS'_bound
        -- Extract an antichain A₀ ⊆ S' of size exactly w
        have h_exists_A0 : ∃ A₀ : Finset α, A₀ ⊆ S' ∧ IsAntichain (· ≤ ·) (A₀ : Set α) ∧ A₀.card = w := by
          unfold HasAntichainBound at hred
          push Not at hred
          rcases hred with ⟨A₀, hA₀S', hA₀anti, hA₀gt⟩
          have hA₀le : A₀.card ≤ w := hS'_bound A₀ hA₀S' hA₀anti
          exact ⟨A₀, hA₀S', hA₀anti, by omega⟩
        obtain ⟨A₀, hA₀S', hA₀anti, hA₀card⟩ := h_exists_A0
        have h𝒞'_card_eq : 𝒞'.card = w := by
          have hcov0 : A₀ ⊆ 𝒞'.biUnion id := by rw [← h𝒞'_eq]; exact hA₀S'
          have hle := dilworth_weak_duality A₀ 𝒞' hA₀anti h𝒞'_chain hcov0
          omega
        -- For each chain C ∈ 𝒞', collect elements belonging to some w-antichain in S'
        let good : Finset α → Finset α := fun C =>
          C.filter (fun x => ∃ A : Finset α, A ⊆ S' ∧ IsAntichain (· ≤ ·) (A : Set α) ∧ A.card = w ∧ x ∈ A)
        have hgood_nonempty : ∀ C ∈ 𝒞', (good C).Nonempty := by
          intro C hC
          have hcov0 : A₀ ⊆ 𝒞'.biUnion id := by rw [← h𝒞'_eq]; exact hA₀S'
          have hhit := tight_antichain_hits_every_chain hA₀anti h𝒞'_chain hcov0
            (by omega) C hC
          rcases hhit with ⟨x, hx⟩
          rw [Finset.mem_inter] at hx
          exact ⟨x, Finset.mem_filter.mpr ⟨hx.2, ⟨A₀, hA₀S', hA₀anti, hA₀card, hx.1⟩⟩⟩
        have hgood_max : ∀ C ∈ 𝒞', ∃ m ∈ good C, ∀ y ∈ good C, y ≤ m := by
          intro C hC
          have hchain_good : IsChain (· ≤ ·) ((good C : Finset α) : Set α) :=
            (h𝒞'_chain C hC).mono (Finset.coe_subset.mpr (Finset.filter_subset _ C))
          exact exists_greatest_in_chain (good C) (hgood_nonempty C hC) hchain_good
        -- Choose topElem C for each C ∈ 𝒞'
        let topElem : Finset α → α := fun C =>
          if h : C ∈ 𝒞' then Classical.choose (hgood_max C h) else a
        have htop_mem_good : ∀ C ∈ 𝒞', topElem C ∈ good C := by
          intro C hC
          simp only [topElem, hC, ↓reduceDIte]
          exact (Classical.choose_spec (hgood_max C hC)).1
        have htop_mem_C : ∀ C ∈ 𝒞', topElem C ∈ C := fun C hC =>
          (Finset.mem_filter.mp (htop_mem_good C hC)).1
        have htop_ge : ∀ C ∈ 𝒞', ∀ y ∈ good C, y ≤ topElem C := by
          intro C hC
          simp only [topElem, hC, ↓reduceDIte]
          exact (Classical.choose_spec (hgood_max C hC)).2
        -- topElem is injective on 𝒞' because 𝒞' is pairwise disjoint
        have htop_inj : Set.InjOn topElem (𝒞' : Set (Finset α)) := by
          intro C₁ hC₁ C₂ hC₂ heq
          by_contra hne
          have hdisj := h𝒞'_disj hC₁ hC₂ hne
          have h1 : topElem C₁ ∈ C₁ := htop_mem_C C₁ hC₁
          have h2 : topElem C₁ ∈ C₂ := heq ▸ htop_mem_C C₂ hC₂
          exact Finset.disjoint_left.mp hdisj h1 h2
        -- X = image of topElem over 𝒞' is an antichain of size w in S'
        let X : Finset α := 𝒞'.image topElem
        have hX_sub_S' : X ⊆ S' := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨C, hC, rfl⟩
          exact h𝒞'_sub C hC (htop_mem_C C hC)
        have hX_card : X.card = w := by
          rw [Finset.card_image_of_injOn htop_inj, h𝒞'_card_eq]
        have hX_anti : IsAntichain (· ≤ ·) (X : Set α) := by
          intro x₁ hx₁ x₂ hx₂ hne hle
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hx₁) with ⟨C₁, hC₁, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hx₂) with ⟨C₂, hC₂, rfl⟩
          have hC_ne : C₁ ≠ C₂ := fun h => hne (congrArg topElem h)
          have hgood2 := (Finset.mem_filter.mp (htop_mem_good C₂ hC₂)).2
          rcases hgood2 with ⟨A₂, hA₂S', hA₂anti, hA₂card, htop2_mem⟩
          have hcov2 : A₂ ⊆ 𝒞'.biUnion id := by rw [← h𝒞'_eq]; exact hA₂S'
          have hhit1 := tight_antichain_hits_every_chain hA₂anti h𝒞'_chain hcov2
            (by omega) C₁ hC₁
          rcases hhit1 with ⟨y, hy⟩
          rw [Finset.mem_inter] at hy
          have hy_good : y ∈ good C₁ :=
            Finset.mem_filter.mpr ⟨hy.2, ⟨A₂, hA₂S', hA₂anti, hA₂card, hy.1⟩⟩
          have hy_le_top1 : y ≤ topElem C₁ := htop_ge C₁ hC₁ y hy_good
          have hy_le_top2 : y ≤ topElem C₂ := le_trans hy_le_top1 hle
          have hy_ne_top2 : y ≠ topElem C₂ := by
            intro heq
            have hdisj := h𝒞'_disj hC₁ hC₂ hC_ne
            exact Finset.disjoint_left.mp hdisj hy.2 (heq ▸ htop_mem_C C₂ hC₂)
          exact hA₂anti hy.1 htop2_mem hy_ne_top2 hy_le_top2
        -- Since insert a X has size w + 1 in S, some element of X is <= a
        have ha_not_X : a ∉ X := fun haX => (Finset.notMem_erase a S) (hX_sub_S' haX)
        have hnot_anti : ¬ IsAntichain (· ≤ ·) ((insert a X : Finset α) : Set α) := by
          intro hanti
          have hsub : insert a X ⊆ S :=
            Finset.insert_subset haS (Subset.trans hX_sub_S' hS'_sub)
          have hcard : (insert a X).card = w + 1 := by
            rw [Finset.card_insert_of_notMem ha_not_X, hX_card]
          have hle := hbound (insert a X) hsub hanti
          omega
        have hex_below : ∃ C₀ ∈ 𝒞', topElem C₀ ≤ a := by
          by_contra hno
          push Not at hno
          apply hnot_anti
          intro u hu v hv huv hle
          simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
          rcases hu with rfl | huX
          · rcases hv with rfl | hvX
            · exact huv rfl
            · have hvS : v ∈ S := hS'_sub (hX_sub_S' hvX)
              exact huv (ha_max v hvS hle).symm
          · rcases hv with rfl | hvX
            · rcases Finset.mem_image.mp huX with ⟨C₀, hC₀, rfl⟩
              exact hno C₀ hC₀ hle
            · exact hX_anti huX hvX huv hle
        obtain ⟨C₀, hC₀, htop0_le_a⟩ := hex_below
        -- Build chain K = {a} ∪ {y ∈ C₀ | y ≤ topElem C₀}
        let K : Finset α := insert a (C₀.filter (fun y => y ≤ topElem C₀))
        have hK_sub : K ⊆ S := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyf
          · exact haS
          · exact hS'_sub (h𝒞'_sub C₀ hC₀ (Finset.mem_filter.mp hyf).1)
        have hK_chain : IsChain (· ≤ ·) (K : Set α) := by
          intro x hx y hy hxy
          simp only [Finset.mem_coe, K, Finset.mem_insert, Finset.mem_filter] at hx hy
          rcases hx with rfl | ⟨hxC, hxle⟩
          · rcases hy with rfl | ⟨_, hyle⟩
            · exact (hxy rfl).elim
            · exact Or.inr (le_trans hyle htop0_le_a)
          · rcases hy with rfl | ⟨hyC, _⟩
            · exact Or.inl (le_trans hxle htop0_le_a)
            · exact h𝒞'_chain C₀ hC₀ hxC hyC hxy
        -- S \ K has cardinality < n and has antichain bound w - 1!
        let S_rem : Finset α := S \ K
        have hS_rem_card : S_rem.card < n := by
          rw [← hSn]
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
          exact ⟨a, haS, fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self a _)⟩
        have hS_rem_bound : HasAntichainBound S_rem (w - 1) := by
          intro A hA hA_anti
          by_contra hgt
          have hA_sub_S : A ⊆ S := Subset.trans hA Finset.sdiff_subset
          have hA_le_w : A.card ≤ w := hbound A hA_sub_S hA_anti
          have hA_eq_w : A.card = w := by omega
          have hA_sub_S' : A ⊆ S' := by
            intro x hx
            have hxs := Finset.mem_sdiff.mp (hA hx)
            refine Finset.mem_erase.mpr ⟨?_, hxs.1⟩
            intro hxa
            exact hxs.2 (hxa ▸ Finset.mem_insert_self a _)
          have hcovA : A ⊆ 𝒞'.biUnion id := by rw [← h𝒞'_eq]; exact hA_sub_S'
          have hhit0 := tight_antichain_hits_every_chain hA_anti h𝒞'_chain hcovA
            (by omega) C₀ hC₀
          rcases hhit0 with ⟨y, hy⟩
          rw [Finset.mem_inter] at hy
          have hy_good : y ∈ good C₀ :=
            Finset.mem_filter.mpr ⟨hy.2, ⟨A, hA_sub_S', hA_anti, hA_eq_w, hy.1⟩⟩
          have hy_le : y ≤ topElem C₀ := htop_ge C₀ hC₀ y hy_good
          have hy_K : y ∈ K := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy.2, hy_le⟩)
          exact (Finset.mem_sdiff.mp (hA hy.1)).2 hy_K
        -- Apply IH to S_rem with bound w - 1
        obtain ⟨𝒞₁, h𝒞₁_card, h𝒞₁_sub, h𝒞₁_chain, h𝒞₁_disj, h𝒞₁_eq⟩ :=
          ih S_rem.card hS_rem_card S_rem (w - 1) rfl hS_rem_bound
        have hK_disj_all : ∀ C ∈ 𝒞₁, Disjoint K C := by
          intro C hC
          rw [Finset.disjoint_left]
          intro x hxK hxC
          exact (Finset.mem_sdiff.mp (h𝒞₁_sub C hC hxC)).2 hxK
        have hK_not_in : K ∉ 𝒞₁ := fun h =>
          Finset.disjoint_left.mp (hK_disj_all K h)
            (Finset.mem_insert_self a _) (Finset.mem_insert_self a _)
        refine ⟨insert K 𝒞₁, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hK_not_in]; omega
        · intro C hC
          rcases Finset.mem_insert.mp hC with rfl | hC₁
          · exact hK_sub
          · exact Subset.trans (h𝒞₁_sub C hC₁) Finset.sdiff_subset
        · intro C hC
          rcases Finset.mem_insert.mp hC with rfl | hC₁
          · exact hK_chain
          · exact h𝒞₁_chain C hC₁
        · rw [Finset.coe_insert]
          exact Set.PairwiseDisjoint.insert h𝒞₁_disj fun C hC _ => hK_disj_all C hC
        · rw [Finset.biUnion_insert, id_eq, ← h𝒞₁_eq]
          ext x
          simp only [Finset.mem_union, S_rem, Finset.mem_sdiff]
          constructor
          · intro hx
            by_cases hxK : x ∈ K
            · exact Or.inl hxK
            · exact Or.inr ⟨hx, hxK⟩
          · rintro (hxK | ⟨hxS, _⟩)
            · exact hK_sub hxK
            · exact hxS
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      exact ⟨∅, Nat.zero_le w, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim, by simp, by simp⟩

/-- **Dilworth's Poset Duality Theorem (1950)**:
    In every finite partial order `(α, ≤)`, there exist an antichain `A` and a pairwise-disjoint
    chain partition `𝒞` of `Finset.univ` with `A.card = 𝒞.card`, and for EVERY antichain `A'`
    and EVERY chain cover `𝒞'` of `α`, `A'.card ≤ A.card = 𝒞.card ≤ 𝒞'.card`. -/
theorem dilworth_poset_duality {α : Type*} [Fintype α] [PartialOrder α] [DecidableEq α] :
    ∃ (A : Finset α) (𝒞 : Finset (Finset α)),
      IsAntichain (· ≤ ·) (A : Set α) ∧
      (∀ C ∈ 𝒞, IsChain (· ≤ ·) (C : Set α)) ∧
      (𝒞 : Set (Finset α)).PairwiseDisjoint id ∧
      Finset.univ = 𝒞.biUnion id ∧
      A.card = 𝒞.card ∧
      (∀ A' : Finset α, IsAntichain (· ≤ ·) (A' : Set α) → A'.card ≤ A.card) ∧
      (∀ 𝒞' : Finset (Finset α), (∀ C ∈ 𝒞', IsChain (· ≤ ·) (C : Set α)) →
        Finset.univ ⊆ 𝒞'.biUnion id → 𝒞.card ≤ 𝒞'.card) := by
  classical
  let antis : Finset (Finset α) :=
    (Finset.univ : Finset (Finset α)).filter (fun A => IsAntichain (· ≤ ·) (A : Set α))
  have hne : antis.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [IsAntichain]
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image antis Finset.card hne
  have hA_anti : IsAntichain (· ≤ ·) (A : Set α) := (Finset.mem_filter.mp hA_mem).2
  have hbound : HasAntichainBound (Finset.univ : Finset α) A.card := by
    intro A' _ hA'_anti
    exact hA_max A' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA'_anti⟩)
  obtain ⟨𝒞, h𝒞_le, _, h𝒞_chain, h𝒞_disj, h𝒞_eq⟩ :=
    dilworth_finset_partition (Fintype.card α) Finset.univ A.card Finset.card_univ hbound
  have hA_le_𝒞 : A.card ≤ 𝒞.card :=
    dilworth_weak_duality A 𝒞 hA_anti h𝒞_chain (by rw [← h𝒞_eq]; exact Finset.subset_univ A)
  have hEq : A.card = 𝒞.card := le_antisymm hA_le_𝒞 h𝒞_le
  refine ⟨A, 𝒞, hA_anti, h𝒞_chain, h𝒞_disj, h𝒞_eq, hEq, ?_, ?_⟩
  · intro A' hA'_anti
    exact hbound A' (Finset.subset_univ A') hA'_anti
  · intro 𝒞' h𝒞'_chain h𝒞'_cov
    have hle := dilworth_weak_duality A 𝒞' hA_anti h𝒞'_chain
      (Subset.trans (Finset.subset_univ A) h𝒞'_cov)
    omega

end DilworthDuality
