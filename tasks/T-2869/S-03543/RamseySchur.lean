import Mathlib

/-!
# Multicolor Finite Ramsey's Theorem (1930), Erdos-Szekeres Binomial Bound (1935),
# & Schur's Monochromatic Sum Theorem (1916)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `erdos_szekeres_ramsey_bound`: **Erdos-Szekeres Quantitative 2-Color Ramsey Bound (1935)** —
   for all `r, s ≥ 1` and every symmetric 2-coloring of edges on `N = Nat.choose (r + s - 2) (r - 1)`
   vertices, there exists either a red clique of size `r` or a blue clique of size `s`.
2. `multicolor_ramsey_theorem`: **Multicolor Finite Ramsey's Theorem (1930)** —
   for any `k ≥ 1` colors and arbitrary target clique sizes `m : Fin k → ℕ`, there exists `N : ℕ`
   such that every symmetric `k`-edge-coloring of `Fin N` contains a monochromatic clique `S` of
   some color `c : Fin k` with `S.card = m c`.
3. `schur_monochromatic_sum_theorem`: **Schur's Theorem (1916)** —
   for every `k ≥ 1`, there exists `N : ℕ` such that every `k`-coloring `χ : ℕ → Fin k` of
   `{1, ..., N - 1}` admits positive integers `a, b, s` with `1 ≤ a`, `1 ≤ b`, `a + b = s < N`,
   and `χ a = χ b ∧ χ b = χ s`.
-/

namespace RamseySchur

open Finset

private lemma exists_subset_of_card_ge {α : Type*} [DecidableEq α] (A : Finset α) (m : ℕ)
    (h : m ≤ A.card) : ∃ f : Fin m ↪ α, ∀ i : Fin m, f i ∈ A := by
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq h
  have heq : Fintype.card (Fin m) = Fintype.card B := by simp [hBcard]
  obtain ⟨e⟩ := Nonempty.intro (Fintype.equivOfCardEq heq)
  refine ⟨⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij)⟩, fun i => hBA (e i).property⟩

private lemma erdos_szekeres_aux :
    ∀ (t r s : ℕ), r + s = t → 1 ≤ r → 1 ≤ s →
      ∀ (col : Fin (Nat.choose (r + s - 2) (r - 1)) → Fin (Nat.choose (r + s - 2) (r - 1)) → Bool),
        (∀ x y, col x y = col y x) →
        (∃ S : Finset (Fin (Nat.choose (r + s - 2) (r - 1))),
          S.card = r ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col x y = true) ∨
        (∃ S : Finset (Fin (Nat.choose (r + s - 2) (r - 1))),
          S.card = s ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col x y = false) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro r s hrs hr1 hs1 col hsym
    by_cases hr_one : r = 1
    · subst hr_one
      have hch : Nat.choose (1 + s - 2) (1 - 1) = 1 := by simp
      let v0 : Fin (Nat.choose (1 + s - 2) (1 - 1)) := ⟨0, by omega⟩
      left
      refine ⟨{v0}, Finset.card_singleton v0, fun x hx y hy hne => ?_⟩
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hne
      exact (hne rfl).elim
    by_cases hs_one : s = 1
    · subst hs_one
      have hch : Nat.choose (r + 1 - 2) (r - 1) = 1 := by
        have : r + 1 - 2 = r - 1 := by omega
        rw [this, Nat.choose_self]
      let v0 : Fin (Nat.choose (r + 1 - 2) (r - 1)) := ⟨0, by omega⟩
      right
      refine ⟨{v0}, Finset.card_singleton v0, fun x hx y hy hne => ?_⟩
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hne
      exact (hne rfl).elim
    have hr2 : 2 ≤ r := by omega
    have hs2 : 2 ≤ s := by omega
    let N : ℕ := Nat.choose (r + s - 2) (r - 1)
    let N₁ : ℕ := Nat.choose ((r - 1) + s - 2) ((r - 1) - 1)
    let N₂ : ℕ := Nat.choose (r + (s - 1) - 2) (r - 1)
    have hpascal : N = N₁ + N₂ := by
      have h1 : r + s - 2 = (r + s - 3) + 1 := by omega
      have h2 : r - 1 = (r - 2) + 1 := by omega
      have h3 : (r - 1) + s - 2 = r + s - 3 := by omega
      have h4 : (r - 1) - 1 = r - 2 := by omega
      have h5 : r + (s - 1) - 2 = r + s - 3 := by omega
      dsimp only [N, N₁, N₂]
      conv_lhs => rw [h1, h2, Nat.choose_succ_succ]
      rw [h3, h4, h5, show (r - 2).succ = r - 1 by omega]
    have hN1_pos : 1 ≤ N₁ := Nat.choose_pos (by omega)
    have hN2_pos : 1 ≤ N₂ := Nat.choose_pos (by omega)
    have hN_pos : 0 < N := by omega
    let v0 : Fin N := ⟨0, hN_pos⟩
    let rest : Finset (Fin N) := Finset.univ.erase v0
    let A : Finset (Fin N) := rest.filter fun v => col v0 v = true
    let B : Finset (Fin N) := rest.filter fun v => col v0 v = false
    have hcard_rest : rest.card = N - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      have h1 := (Finset.mem_filter.mp hxA).2
      have h2 := (Finset.mem_filter.mp hxB).2
      rw [h1] at h2; cases h2
    have hunion : A ∪ B = rest := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, A, B]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        cases hc : col v0 x
        · right; exact ⟨hx, rfl⟩
        · left; exact ⟨hx, rfl⟩
    have hsum_card : A.card + B.card = N - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard_rest]
    -- Pigeonhole: either A.card ≥ N₁ or B.card ≥ N₂!
    by_cases hA : N₁ ≤ A.card
    · obtain ⟨emb, hemb⟩ := exists_subset_of_card_ge A N₁ hA
      let col' : Fin N₁ → Fin N₁ → Bool := fun i j => col (emb i) (emb j)
      have hsym' : ∀ i j, col' i j = col' j i := fun i j => hsym (emb i) (emb j)
      rcases ih ((r - 1) + s) (by omega) (r - 1) s rfl (by omega) hs1 col' hsym' with
        ⟨S, hScard, hStrue⟩ | ⟨S, hScard, hSfalse⟩
      · left
        let S' : Finset (Fin N) := insert v0 (S.image emb)
        have hv0_not : v0 ∉ S.image emb := by
          intro hm
          rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
          have hmemA : emb i ∈ A := hemb i
          have hmemR : emb i ∈ rest := (Finset.mem_filter.mp hmemA).1
          exact (Finset.mem_erase.mp hmemR).1 hi
        refine ⟨S', ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hv0_not, Finset.card_image_of_injective _ emb.injective, hScard]
          omega
        · intro x hx y hy hne
          rcases Finset.mem_insert.mp hx with rfl | hxS <;>
          rcases Finset.mem_insert.mp hy with rfl | hyS
          · exact (hne rfl).elim
          · rcases Finset.mem_image.mp hyS with ⟨j, _, rfl⟩
            exact (Finset.mem_filter.mp (hemb j)).2
          · rcases Finset.mem_image.mp hxS with ⟨i, _, rfl⟩
            rw [hsym]; exact (Finset.mem_filter.mp (hemb i)).2
          · rcases Finset.mem_image.mp hxS with ⟨i, hiS, rfl⟩
            rcases Finset.mem_image.mp hyS with ⟨j, hjS, rfl⟩
            exact hStrue i hiS j hjS (fun hij => hne (congrArg emb hij))
      · right
        refine ⟨S.image emb, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ emb.injective, hScard]
        · intro x hx y hy hne
          rcases Finset.mem_image.mp hx with ⟨i, hiS, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨j, hjS, rfl⟩
          exact hSfalse i hiS j hjS (fun hij => hne (congrArg emb hij))
    · have hB : N₂ ≤ B.card := by omega
      obtain ⟨emb, hemb⟩ := exists_subset_of_card_ge B N₂ hB
      let col' : Fin N₂ → Fin N₂ → Bool := fun i j => col (emb i) (emb j)
      have hsym' : ∀ i j, col' i j = col' j i := fun i j => hsym (emb i) (emb j)
      rcases ih (r + (s - 1)) (by omega) r (s - 1) rfl hr1 (by omega) col' hsym' with
        ⟨S, hScard, hStrue⟩ | ⟨S, hScard, hSfalse⟩
      · left
        refine ⟨S.image emb, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ emb.injective, hScard]
        · intro x hx y hy hne
          rcases Finset.mem_image.mp hx with ⟨i, hiS, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨j, hjS, rfl⟩
          exact hStrue i hiS j hjS (fun hij => hne (congrArg emb hij))
      · right
        let S' : Finset (Fin N) := insert v0 (S.image emb)
        have hv0_not : v0 ∉ S.image emb := by
          intro hm
          rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
          have hmemB : emb i ∈ B := hemb i
          have hmemR : emb i ∈ rest := (Finset.mem_filter.mp hmemB).1
          exact (Finset.mem_erase.mp hmemR).1 hi
        refine ⟨S', ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hv0_not, Finset.card_image_of_injective _ emb.injective, hScard]
          omega
        · intro x hx y hy hne
          rcases Finset.mem_insert.mp hx with rfl | hxS <;>
          rcases Finset.mem_insert.mp hy with rfl | hyS
          · exact (hne rfl).elim
          · rcases Finset.mem_image.mp hyS with ⟨j, _, rfl⟩
            exact (Finset.mem_filter.mp (hemb j)).2
          · rcases Finset.mem_image.mp hxS with ⟨i, _, rfl⟩
            rw [hsym]; exact (Finset.mem_filter.mp (hemb i)).2
          · rcases Finset.mem_image.mp hxS with ⟨i, hiS, rfl⟩
            rcases Finset.mem_image.mp hyS with ⟨j, hjS, rfl⟩
            exact hSfalse i hiS j hjS (fun hij => hne (congrArg emb hij))

/-- **Erdos-Szekeres Quantitative 2-Color Ramsey Bound (1935)** (proved 100% from scratch):
    Every symmetric 2-edge-coloring of `K_N` with `N = Nat.choose (r + s - 2) (r - 1)` (`r, s ≥ 1`)
    contains either a `true`-monochromatic `r`-clique or a `false`-monochromatic `s`-clique. -/
theorem erdos_szekeres_ramsey_bound (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (col : Fin (Nat.choose (r + s - 2) (r - 1)) → Fin (Nat.choose (r + s - 2) (r - 1)) → Bool)
    (hsym : ∀ x y, col x y = col y x) :
    (∃ S : Finset (Fin (Nat.choose (r + s - 2) (r - 1))),
      S.card = r ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col x y = true) ∨
    (∃ S : Finset (Fin (Nat.choose (r + s - 2) (r - 1))),
      S.card = s ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col x y = false) :=
  erdos_szekeres_aux (r + s) r s rfl hr hs col hsym

private lemma multicolor_ramsey_aux (k : ℕ) (_hk : 1 ≤ k) :
    ∀ (sumM : ℕ) (m : Fin k → ℕ), (∑ c : Fin k, m c) = sumM →
      ∃ N : ℕ, 1 ≤ N ∧
        ∀ (col : Fin N → Fin N → Fin k), (∀ x y, col x y = col y x) →
          ∃ (c : Fin k) (S : Finset (Fin N)),
            S.card = m c ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col x y = c := by
  intro sumM
  induction sumM using Nat.strong_induction_on with
  | ind sumM ih =>
    intro m hsum
    by_cases hsmall : ∃ c : Fin k, m c ≤ 1
    · obtain ⟨c0, hc0⟩ := hsmall
      refine ⟨1, le_rfl, fun col _ => ?_⟩
      by_cases h0 : m c0 = 0
      · exact ⟨c0, ∅, by simp [h0], fun _ h => (Finset.notMem_empty _ h).elim⟩
      · have h1 : m c0 = 1 := by omega
        refine ⟨c0, {⟨0, Nat.zero_lt_one⟩}, by simp [h1], fun x hx y hy hne => ?_⟩
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hne
        exact (hne rfl).elim
    · push Not at hsmall
      have hge2 : ∀ c : Fin k, 2 ≤ m c := fun c => hsmall c
      have hsub_ex : ∀ c : Fin k,
          ∃ Nc : ℕ, 1 ≤ Nc ∧
            ∀ (col : Fin Nc → Fin Nc → Fin k), (∀ x y, col x y = col y x) →
              ∃ (d : Fin k) (S : Finset (Fin Nc)),
                S.card = Function.update m c (m c - 1) d ∧
                ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col x y = d := by
        intro c
        let m' : Fin k → ℕ := Function.update m c (m c - 1)
        have hsum' : (∑ d : Fin k, m' d) < sumM := by
          have h1 := Finset.add_sum_erase Finset.univ m (Finset.mem_univ c)
          have h2 := Finset.add_sum_erase Finset.univ m' (Finset.mem_univ c)
          have hrest : ∑ d ∈ Finset.univ.erase c, m' d = ∑ d ∈ Finset.univ.erase c, m d := by
            refine Finset.sum_congr rfl fun d hd => ?_
            exact Function.update_of_ne (Finset.mem_erase.mp hd).1 (m c - 1) m
          have hmc' : m' c = m c - 1 := Function.update_self c (m c - 1) m
          have hge := hge2 c
          omega
        exact ih (∑ d : Fin k, m' d) hsum' m' rfl
      choose Nc hNc_pos hNc_ram using hsub_ex
      let N : ℕ := 2 + ∑ c : Fin k, (Nc c - 1)
      refine ⟨N, by omega, fun col hsym => ?_⟩
      let v0 : Fin N := ⟨0, by omega⟩
      let rest : Finset (Fin N) := Finset.univ.erase v0
      let F : Fin k → Finset (Fin N) := fun c => rest.filter fun v => col v0 v = c
      have hrest_card : rest.card = 1 + ∑ c : Fin k, (Nc c - 1) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
        omega
      have hsum_F : ∑ c : Fin k, (F c).card = rest.card := by
        have h1 : rest = Finset.univ.biUnion F := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, F]
          exact ⟨fun hx => ⟨col v0 x, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
        have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin k)) : Set (Fin k)) F := by
          intro c₁ _ c₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x h1 h2
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          exact hne (e1.symm.trans e2)
        rw [h1, Finset.card_biUnion hdisj]
      -- Pigeonhole: some color c0 has (F c0).card ≥ Nc c0!
      have hex_c0 : ∃ c0 : Fin k, Nc c0 ≤ (F c0).card := by
        by_contra hall
        push Not at hall
        have hle : ∑ c : Fin k, (F c).card ≤ ∑ c : Fin k, (Nc c - 1) :=
          Finset.sum_le_sum fun c _ => by have := hall c; have := hNc_pos c; omega
        omega
      obtain ⟨c0, hc0_card⟩ := hex_c0
      obtain ⟨emb, hemb⟩ := exists_subset_of_card_ge (F c0) (Nc c0) hc0_card
      let col' : Fin (Nc c0) → Fin (Nc c0) → Fin k := fun i j => col (emb i) (emb j)
      have hsym' : ∀ i j, col' i j = col' j i := fun i j => hsym (emb i) (emb j)
      obtain ⟨d, S, hScard, hSmono⟩ := hNc_ram c0 col' hsym'
      by_cases hdc : d = c0
      · subst hdc
        rw [Function.update_self] at hScard
        let S' : Finset (Fin N) := insert v0 (S.image emb)
        have hv0_not : v0 ∉ S.image emb := by
          intro hm
          rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
          have hmemR : emb i ∈ rest := (Finset.mem_filter.mp (hemb i)).1
          exact (Finset.mem_erase.mp hmemR).1 hi
        refine ⟨d, S', ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hv0_not, Finset.card_image_of_injective _ emb.injective, hScard]
          have := hge2 d
          omega
        · intro x hx y hy hne
          rcases Finset.mem_insert.mp hx with rfl | hxS <;>
          rcases Finset.mem_insert.mp hy with rfl | hyS
          · exact (hne rfl).elim
          · rcases Finset.mem_image.mp hyS with ⟨j, _, rfl⟩
            exact (Finset.mem_filter.mp (hemb j)).2
          · rcases Finset.mem_image.mp hxS with ⟨i, _, rfl⟩
            rw [hsym]; exact (Finset.mem_filter.mp (hemb i)).2
          · rcases Finset.mem_image.mp hxS with ⟨i, hiS, rfl⟩
            rcases Finset.mem_image.mp hyS with ⟨j, hjS, rfl⟩
            exact hSmono i hiS j hjS (fun hij => hne (congrArg emb hij))
      · rw [Function.update_of_ne hdc] at hScard
        refine ⟨d, S.image emb, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ emb.injective, hScard]
        · intro x hx y hy hne
          rcases Finset.mem_image.mp hx with ⟨i, hiS, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨j, hjS, rfl⟩
          exact hSmono i hiS j hjS (fun hij => hne (congrArg emb hij))

/-- **Multicolor Finite Ramsey's Theorem (1930)** (proved 100% from scratch):
    For every `k ≥ 1` and clique targets `m : Fin k → ℕ`, there exists `N ≥ 1` such that every
    symmetric `k`-edge-coloring of `Fin N` contains a monochromatic clique of color `c` and size `m c`. -/
theorem multicolor_ramsey_theorem (k : ℕ) (hk : 1 ≤ k) (m : Fin k → ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ (col : Fin N → Fin N → Fin k), (∀ x y, col x y = col y x) →
        ∃ (c : Fin k) (S : Finset (Fin N)),
          S.card = m c ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col x y = c :=
  multicolor_ramsey_aux k hk (∑ c : Fin k, m c) m rfl

/-- **Schur's Monochromatic Sum Theorem (1916)** (proved 100% from scratch):
    For every `k ≥ 1`, there exists `N ≥ 1` such that every `k`-coloring `χ : ℕ → Fin k` admits
    positive integers `a, b, s` with `1 ≤ a`, `1 ≤ b`, `a + b = s < N`, and `χ a = χ b = χ s`. -/
theorem schur_monochromatic_sum_theorem (k : ℕ) (hk : 1 ≤ k) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ χ : ℕ → Fin k,
        ∃ a b s : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b = s ∧ s < N ∧ χ a = χ b ∧ χ b = χ s := by
  obtain ⟨N, hN_pos, hram⟩ := multicolor_ramsey_theorem k hk (fun _ => 3)
  refine ⟨N, hN_pos, fun χ => ?_⟩
  let col : Fin N → Fin N → Fin k := fun i j =>
    if i.val ≤ j.val then χ (j.val - i.val) else χ (i.val - j.val)
  have hsym : ∀ i j : Fin N, col i j = col j i := by
    intro i j
    dsimp only [col]
    by_cases h1 : i.val ≤ j.val
    · by_cases h2 : j.val ≤ i.val
      · have heq : i.val = j.val := le_antisymm h1 h2
        simp [heq]
      · simp [h1, h2]
    · have h2 : j.val ≤ i.val := le_of_not_ge h1
      simp [h1, h2]
  obtain ⟨c, S, hScard, hSmono⟩ := hram col hsym
  let L : List (Fin N) := S.sort (· ≤ ·)
  have hL_len : L.length = 3 := by rw [Finset.length_sort, hScard]
  have hL_nd : L.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hL_pw : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  match hL_eq : L with
  | [x, y, z] =>
    have hxy_le : x ≤ y := (List.pairwise_cons.mp hL_pw).1 y (by simp)
    have hyz_le : y ≤ z := (List.pairwise_cons.mp (List.pairwise_cons.mp hL_pw).2).1 z (by simp)
    have hxy_ne : x ≠ y := fun h => (List.nodup_cons.mp hL_nd).1 (by simp [h])
    have hxz_ne : x ≠ z := fun h => (List.nodup_cons.mp hL_nd).1 (by simp [h])
    have hyz_ne : y ≠ z := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hL_nd).2).1 (by simp [h])
    have hxy_lt : x.val < y.val := lt_of_le_of_ne hxy_le (fun h => hxy_ne (Fin.ext h))
    have hyz_lt : y.val < z.val := lt_of_le_of_ne hyz_le (fun h => hyz_ne (Fin.ext h))
    have hxS : x ∈ S := (Finset.mem_sort (· ≤ ·)).mp (show x ∈ L from hL_eq ▸ by simp)
    have hyS : y ∈ S := (Finset.mem_sort (· ≤ ·)).mp (show y ∈ L from hL_eq ▸ by simp)
    have hzS : z ∈ S := (Finset.mem_sort (· ≤ ·)).mp (show z ∈ L from hL_eq ▸ by simp)
    have hc_xy : χ (y.val - x.val) = c := by
      have h := hSmono x hxS y hyS hxy_ne
      simpa [col, hxy_le] using h
    have hc_yz : χ (z.val - y.val) = c := by
      have h := hSmono y hyS z hzS hyz_ne
      simpa [col, hyz_le] using h
    have hc_xz : χ (z.val - x.val) = c := by
      have h := hSmono x hxS z hzS hxz_ne
      simpa [col, le_trans hxy_le hyz_le] using h
    refine ⟨y.val - x.val, z.val - y.val, z.val - x.val, by omega, by omega, by omega, by omega, ?_, ?_⟩
    · exact hc_xy.trans hc_yz.symm
    · exact hc_yz.trans hc_xz.symm
  | [] => simp at hL_len
  | [_] => simp at hL_len
  | [_, _] => simp at hL_len
  | _ :: _ :: _ :: _ :: _ => simp at hL_len

end RamseySchur
