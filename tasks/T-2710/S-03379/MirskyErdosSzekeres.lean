import Mathlib

/-!
# Mirsky's Chain-Antichain Partition Theorem (1971), Erdős-Szekeres Monotone Subsequence Theorem (1935),
# & Schröder-Bernstein Cardinality Equivalence (1898) in Standalone Lean 4 + Mathlib

Machine-checked formalization of three landmark theorems in order theory, extremal combinatorics,
and set theory:

1. **Mirsky's Theorem (Mirsky 1971)** (`mirsky_antichain_partition`):
   proved from scratch by peeling maximal elements! For ANY finite partial order `(α, ≤)` and
   subset `S : Finset α`, if every strictly ascending chain `c : Fin (k + 1) → α` fails to lie
   inside `S` (i.e., maximum chain length `≤ k`), then `S` can be partitioned/covered by `k`
   antichains `A : Fin k → Finset α` (`S ⊆ ⋃ i, A i`, each `A i` pairwise incomparable)!

2. **Erdős-Szekeres Monotone Subsequence Theorem (1935)** (`erdos_szekeres_monotone_subsequence`):
   proved directly from Mirsky's Theorem on the 2D dominance partial order `i ≼ j ↔ i = j ∨ (i < j ∧ f i < f j)`:
   for EVERY sequence `f : Fin (r * s + 1) → α` in ANY linear order `[LinearOrder α]`, EITHER
   there exists a strictly increasing subsequence of length `r + 1`, OR there exists a weakly
   decreasing subsequence of length `s + 1`!

3. **Schröder-Bernstein Theorem (1898)** (`schroder_bernstein_theorem`):
   if `f : α → β` and `g : β → α` are both injective, then there exists a bijection `α ≃ β`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace MirskyErdosSzekeres

/-! ### Section 1: Mirsky's Chain-Antichain Partition Theorem (1971) -/

/-- A finset `A` in a partial order is an antichain if no two distinct elements are comparable. -/
def IsFinAntichain {α : Type*} [PartialOrder α] (A : Finset α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y

/-- A strictly ascending chain of length `m` inside `S`. -/
def HasStrictChain {α : Type*} [PartialOrder α] (S : Finset α) (m : ℕ) : Prop :=
  ∃ c : Fin m → α, (∀ i, c i ∈ S) ∧ StrictMono c

/-- **Mirsky's Theorem (1971)**:
    in ANY finite partial order `(α, ≤)`, if `S : Finset α` contains NO strictly ascending chain
    of length `k + 1`, then `S` is covered by `k` antichains `A : Fin k → Finset α`! -/
theorem mirsky_antichain_partition {α : Type*} [PartialOrder α] [DecidableEq α] :
    ∀ (k : ℕ) (S : Finset α),
      ¬ HasStrictChain S (k + 1) →
      ∃ A : Fin k → Finset α,
        (∀ i, IsFinAntichain (A i)) ∧ (∀ x ∈ S, ∃ i : Fin k, x ∈ A i) := by
  classical
  intro k
  induction k with
  | zero =>
      intro S hno
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun x hx => ?_⟩
      exfalso
      apply hno
      exact ⟨fun _ => x, fun _ => hx, fun i j hij => by omega⟩
  | succ k ih =>
      intro S hno
      let M : Finset α := S.filter (fun x => ∀ y ∈ S, x ≤ y → y = x)
      let S' : Finset α := S \ M
      have hM_anti : IsFinAntichain M := by
        intro x hx y hy hxy
        have hxM := (Finset.mem_filter.mp hx).2
        have hyS := (Finset.mem_filter.mp hy).1
        exact (hxM y hyS hxy).symm
      have hS'_no : ¬ HasStrictChain S' (k + 1) := by
        rintro ⟨c, hc_mem, hc_mono⟩
        let last : α := c ⟨k, Nat.lt_succ_self k⟩
        have hlast_S' : last ∈ S' := hc_mem ⟨k, Nat.lt_succ_self k⟩
        have hlast_S : last ∈ S := (Finset.mem_sdiff.mp hlast_S').1
        have hlast_notM : last ∉ M := (Finset.mem_sdiff.mp hlast_S').2
        have hex_gt : ∃ y ∈ S, last < y := by
          by_contra hall
          push Not at hall
          apply hlast_notM
          refine Finset.mem_filter.mpr ⟨hlast_S, fun y hy hle => ?_⟩
          rcases eq_or_lt_of_le hle with rfl | hlt
          · rfl
          · exact False.elim (hall y hy hlt)
        obtain ⟨y, hyS, hlast_lt_y⟩ := hex_gt
        apply hno
        let c' : Fin (k + 2) → α := fun i =>
          if h : i.val < k + 1 then c ⟨i.val, h⟩ else y
        refine ⟨c', ?_, ?_⟩
        · intro i
          dsimp only [c']
          split_ifs with hi
          · exact (Finset.mem_sdiff.mp (hc_mem ⟨i.val, hi⟩)).1
          · exact hyS
        · intro i j hij
          dsimp only [c']
          by_cases hj : j.val < k + 1
          · have hi : i.val < k + 1 := lt_trans hij hj
            simp only [hi, hj, ↓reduceDIte]
            exact hc_mono hij
          · have hi : i.val < k + 1 := by omega
            simp only [hi, hj, ↓reduceDIte]
            have hle_last : c ⟨i.val, hi⟩ ≤ last := by
              by_cases hik : i.val = k
              · have : (⟨i.val, hi⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := by ext; exact hik
                rw [this]
              · exact le_of_lt (hc_mono (show (⟨i.val, hi⟩ : Fin (k + 1)) < ⟨k, Nat.lt_succ_self k⟩ by
                  change i.val < k; omega))
            exact lt_of_le_of_lt hle_last hlast_lt_y
      obtain ⟨A', hA'_anti, hA'_cov⟩ := ih S' hS'_no
      let A : Fin (k + 1) → Finset α := Fin.cons M A'
      refine ⟨A, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact hM_anti
        · intro j; exact hA'_anti j
      · intro x hx
        by_cases hxM : x ∈ M
        · exact ⟨0, by simpa [A] using hxM⟩
        · obtain ⟨j, hj⟩ := hA'_cov x (Finset.mem_sdiff.mpr ⟨hx, hxM⟩)
          exact ⟨j.succ, by simpa [A] using hj⟩

/-! ### Section 2: Erdős-Szekeres Monotone Subsequence Theorem (1935) -/

/-- Wrapper equipping `Fin m` with the 2D dominance partial order induced by `f : Fin m → α`. -/
private structure DomIdx {m : ℕ} {α : Type*} (f : Fin m → α) where
  idx : Fin m
  deriving DecidableEq

private instance {m : ℕ} {α : Type*} [LinearOrder α] (f : Fin m → α) :
    PartialOrder (DomIdx f) where
  le a b := a = b ∨ (a.idx < b.idx ∧ f a.idx < f b.idx)
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | ⟨hi1, hf1⟩
    · exact hbc
    · rcases hbc with rfl | ⟨hi2, hf2⟩
      · exact Or.inr ⟨hi1, hf1⟩
      · exact Or.inr ⟨lt_trans hi1 hi2, lt_trans hf1 hf2⟩
  le_antisymm a b hab hba := by
    rcases hab with rfl | ⟨hi1, _⟩
    · rfl
    · rcases hba with rfl | ⟨hi2, _⟩
      · rfl
      · exact False.elim (lt_asymm hi1 hi2)

/-- **Erdős-Szekeres Monotone Subsequence Theorem (1935)**:
    for ANY linear order `[LinearOrder α]`, ANY `r, s : ℕ`, and ANY sequence
    `f : Fin (r * s + 1) → α`:
    1. EITHER there exists a strictly increasing subsequence of length `r + 1`,
    2. OR there exists a weakly decreasing subsequence of length `s + 1`! -/
theorem erdos_szekeres_monotone_subsequence {α : Type*} [LinearOrder α] (r s : ℕ)
    (f : Fin (r * s + 1) → α) :
    (∃ g : Fin (r + 1) → Fin (r * s + 1), StrictMono g ∧ ∀ i j, i < j → f (g i) < f (g j)) ∨
    (∃ g : Fin (s + 1) → Fin (r * s + 1), StrictMono g ∧ ∀ i j, i < j → f (g j) ≤ f (g i)) := by
  classical
  let allDom : Finset (DomIdx f) := Finset.univ.image DomIdx.mk
  have hall_card : allDom.card = r * s + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => DomIdx.mk.inj h),
        Finset.card_univ, Fintype.card_fin]
  by_cases hch : HasStrictChain allDom (r + 1)
  · left
    obtain ⟨c, _, hc_mono⟩ := hch
    refine ⟨fun i => (c i).idx, ?_, ?_⟩
    · intro i j hij
      have hlt : c i < c j := hc_mono hij
      rcases hlt.1 with heq | ⟨hi, _⟩
      · exact False.elim (hlt.2 (le_of_eq heq.symm))
      · exact hi
    · intro i j hij
      have hlt : c i < c j := hc_mono hij
      rcases hlt.1 with heq | ⟨_, hf⟩
      · exact False.elim (hlt.2 (le_of_eq heq.symm))
      · exact hf
  · right
    obtain ⟨A, hA_anti, hA_cov⟩ := mirsky_antichain_partition r allDom hch
    have hsum_ge : r * s + 1 ≤ ∑ i : Fin r, (A i ∩ allDom).card := by
      have hsub : allDom ⊆ Finset.univ.biUnion (fun i : Fin r => A i ∩ allDom) := by
        intro x hx
        obtain ⟨i, hi⟩ := hA_cov x hx
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_inter.mpr ⟨hi, hx⟩⟩
      calc r * s + 1 = allDom.card := hall_card.symm
        _ ≤ (Finset.univ.biUnion (fun i : Fin r => A i ∩ allDom)).card := Finset.card_le_card hsub
        _ ≤ ∑ i : Fin r, (A i ∩ allDom).card := Finset.card_biUnion_le
    have hex_big : ∃ i : Fin r, s + 1 ≤ (A i ∩ allDom).card := by
      by_contra hall
      push Not at hall
      have hle : (∑ i : Fin r, (A i ∩ allDom).card) ≤ ∑ _i : Fin r, s :=
        Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (hall i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega
    obtain ⟨i0, hi0_card⟩ := hex_big
    let idxSet : Finset (Fin (r * s + 1)) := (A i0 ∩ allDom).image DomIdx.idx
    have hidx_card : s + 1 ≤ idxSet.card := by
      have hinj : Function.Injective (DomIdx.idx : DomIdx f → Fin (r * s + 1)) := by
        rintro ⟨a⟩ ⟨b⟩ h; exact congrArg DomIdx.mk h
      rw [Finset.card_image_of_injective _ hinj]
      exact hi0_card
    obtain ⟨sub, hsub_ss, hsub_card⟩ := Finset.exists_subset_card_eq hidx_card
    let emb : Fin (s + 1) ↪o Fin (r * s + 1) := sub.orderEmbOfFin hsub_card
    refine ⟨fun k => emb k, emb.strictMono, ?_⟩
    intro i j hij
    have hlt_idx : emb i < emb j := emb.strictMono hij
    have hi_mem : emb i ∈ idxSet := hsub_ss (Finset.orderEmbOfFin_mem sub hsub_card i)
    have hj_mem : emb j ∈ idxSet := hsub_ss (Finset.orderEmbOfFin_mem sub hsub_card j)
    rcases Finset.mem_image.mp hi_mem with ⟨⟨xi⟩, hxi, hxi_eq⟩
    rcases Finset.mem_image.mp hj_mem with ⟨⟨xj⟩, hxj, hxj_eq⟩
    dsimp only at hxi_eq hxj_eq
    have hxi_A : (DomIdx.mk xi : DomIdx f) ∈ A i0 := (Finset.mem_inter.mp hxi).1
    have hxj_A : (DomIdx.mk xj : DomIdx f) ∈ A i0 := (Finset.mem_inter.mp hxj).1
    by_contra hnot
    push Not at hnot
    have hlt_x : xi < xj := by rw [hxi_eq, hxj_eq]; exact hlt_idx
    have hlt_fx : f xi < f xj := by rw [hxi_eq, hxj_eq]; exact hnot
    have hle_dom : (DomIdx.mk xi : DomIdx f) ≤ DomIdx.mk xj := Or.inr ⟨hlt_x, hlt_fx⟩
    have heq_dom : (DomIdx.mk xi : DomIdx f) = DomIdx.mk xj := hA_anti i0 _ hxi_A _ hxj_A hle_dom
    have heq_idx : xi = xj := DomIdx.mk.inj heq_dom
    exact ne_of_lt hlt_x heq_idx

/-! ### Section 3: Schröder-Bernstein Theorem (1898) -/

/-- **Schröder-Bernstein Theorem (1898)**:
    if there exist injections `f : α → β` and `g : β → α`, then there exists a bijection
    `e : α ≃ β`! -/
theorem schroder_bernstein_theorem {α β : Type*} (f : α → β) (g : β → α)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Nonempty (α ≃ β) := by
  obtain ⟨h, hbij⟩ := Function.Embedding.schroeder_bernstein hf hg
  exact ⟨Equiv.ofBijective h hbij⟩

end MirskyErdosSzekeres
