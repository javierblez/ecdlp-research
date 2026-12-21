import Mathlib

/-!
# Euler's Pentagonal Number Theorem (1750) via Franklin's Involution (1881)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `slope` & `IsPentagonal`: Combinatorial base `b = min(S)`, maximum `M = max(S)`, and slope `s`
   (length of the maximal top consecutive run `{M, M-1, ..., M-(s-1)} ⊆ S`) for distinct-part
   partitions `S : Finset ℕ`.
2. `franklinStep`: **Franklin's Explicit 2-Element Finset Involution (1881)** on all non-pentagonal
   distinct-part partitions:
   - Move A (`b ≤ s`): `insert (M + 1) ((S.erase b).erase (M - b + 1))` (decreases card by 1).
   - Move B (`s < b`): `insert s (insert (M - s) (S.erase M))` (increases card by 1).
3. `franklin_involution`: Proves `franklinStep` preserves positivity, exact sum `n`, non-pentagonality,
   flips cardinality parity (`Even S.card ↔ Odd (franklinStep S).card`), and satisfies
   `franklinStep (franklinStep S) = S`.
4. `pentagonal_unique`: At most one pentagonal distinct-part partition exists for any `n : ℕ`,
   occurring precisely when `n = k * (3 * k - 1) / 2` or `n = k * (3 * k + 1) / 2` (length `k`).
5. `euler_pentagonal_number_theorem`: **Euler's Pentagonal Number Theorem (1750)** —
   for every `n : ℕ`,
   `(Fintype.card (EvenDistPart n) : ℤ) - (Fintype.card (OddDistPart n) : ℤ) = pentagonalSign n`.
-/

namespace EulerPentagonalFranklin

open Finset

/-- Distinct positive parts summing to `n`, stored inside `Finset (Fin (n + 1))` for `Fintype`. -/
abbrev DistPart (n : ℕ) : Type :=
  { S : Finset (Fin (n + 1)) // (∀ x ∈ S, 1 ≤ x.val) ∧ (∑ x ∈ S, x.val) = n }

/-- Distinct-part partitions of `n` with EVEN number of parts. -/
abbrev EvenDistPart (n : ℕ) : Type := { P : DistPart n // Even P.1.card }

/-- Distinct-part partitions of `n` with ODD number of parts. -/
abbrev OddDistPart (n : ℕ) : Type := { P : DistPart n // Odd P.1.card }

/-- Exact generalized pentagonal numbers `k(3k-1)/2` and `k(3k+1)/2`. -/
def pentNeg (k : ℕ) : ℕ := k * (3 * k - 1) / 2
def pentPos (k : ℕ) : ℕ := k * (3 * k + 1) / 2

/-- Euler's pentagonal sign function: `1` at `n = 0`, `(-1)^k` at `n = pentNeg k` or `pentPos k` (`k ≥ 1`),
    and `0` otherwise. -/
noncomputable def pentagonalSign (n : ℕ) : ℤ :=
  open Classical in
  if n = 0 then 1
  else if h : ∃ k : ℕ, 1 ≤ k ∧ (n = pentNeg k ∨ n = pentPos k) then
    (-1 : ℤ) ^ (Classical.choose h)
  else 0

/-- Raw valid distinct-part set in `Finset ℕ`. -/
def IsDistSet (n : ℕ) (S : Finset ℕ) : Prop :=
  (∀ x ∈ S, 1 ≤ x) ∧ (∑ x ∈ S, x) = n

/-- Slope of a nonempty set `S : Finset ℕ` of positive integers: smallest `t` with `max(S) - t ∉ S`. -/
noncomputable def slope (S : Finset ℕ) : ℕ :=
  open Classical in
  if h : S.Nonempty then
    if hex : ∃ t : ℕ, S.max' h - t ∉ S then Nat.find hex else 0
  else 0

private lemma slope_spec {S : Finset ℕ} (hne : S.Nonempty) (hpos : ∀ x ∈ S, 1 ≤ x) :
    let M := S.max' hne
    let s := slope S
    1 ≤ s ∧ s ≤ M ∧ (∀ j < s, M - j ∈ S) ∧ M - s ∉ S := by
  classical
  let M := S.max' hne
  have hM_in : M ∈ S := Finset.max'_mem S hne
  have hM_pos : 1 ≤ M := hpos M hM_in
  have hex : ∃ t : ℕ, S.max' hne - t ∉ S := ⟨M, fun h => by have := hpos 0 (by simpa [M] using h); omega⟩
  have hs_eq : slope S = Nat.find hex := by
    unfold slope
    simp only [hne, ↓reduceDIte, hex]
  have hnot_s : M - slope S ∉ S := hs_eq ▸ Nat.find_spec hex
  have hall : ∀ j < slope S, M - j ∈ S := by
    intro j hj
    rw [hs_eq] at hj
    by_contra hnot
    exact Nat.find_min hex hj hnot
  have hs1 : 1 ≤ slope S := by
    by_contra h0
    have hs0 : slope S = 0 := by omega
    rw [hs0, Nat.sub_zero] at hnot_s
    exact hnot_s hM_in
  have hsM : slope S ≤ M := by
    rw [hs_eq]
    exact Nat.find_min' hex (fun h => by have := hpos 0 (by simpa [M] using h); omega)
  exact ⟨hs1, hsM, hall, hnot_s⟩

private lemma slope_eq_of_run {S : Finset ℕ} (hne : S.Nonempty) (hpos : ∀ x ∈ S, 1 ≤ x)
    {t : ℕ} (hall : ∀ j < t, S.max' hne - j ∈ S) (hnot : S.max' hne - t ∉ S) :
    slope S = t := by
  obtain ⟨_, _, hall_s, hnot_s⟩ := slope_spec hne hpos
  by_contra hne_st
  rcases lt_or_gt_of_ne hne_st with hlt | hgt
  · exact hnot_s (hall (slope S) hlt)
  · exact hnot (hall_s t hgt)

/-- Consecutive block `{a, a + 1, ..., a + k - 1}`. -/
private def block (a k : ℕ) : Finset ℕ := (Finset.range k).image (fun j => a + j)

private lemma mem_block {a k x : ℕ} : x ∈ block a k ↔ a ≤ x ∧ x < a + k := by
  unfold block
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - a, by omega, by omega⟩

private lemma card_block (a k : ℕ) : (block a k).card = k := by
  unfold block
  rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]

private lemma sum_block (a k : ℕ) : 2 * (∑ x ∈ block a k, x) = k * (2 * a + k - 1) := by
  unfold block
  rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    cases k with
    | zero => simp
    | succ k' =>
      have : 2 * (∑ x ∈ Finset.range (k' + 1), (a + x)) = (k' + 1) * (2 * a + (k' + 1) - 1) := ih
      have h1 : 2 * a + (k' + 1) - 1 = 2 * a + k' := by omega
      have h2 : 2 * a + (k' + 1 + 1) - 1 = 2 * a + k' + 1 := by omega
      rw [h1] at this
      rw [h2]
      linarith

private lemma block_subset_of_slope {S : Finset ℕ} (hne : S.Nonempty) (hpos : ∀ x ∈ S, 1 ≤ x) :
    block (S.max' hne + 1 - slope S) (slope S) ⊆ S := by
  obtain ⟨hs1, hsM, hall, _⟩ := slope_spec hne hpos
  intro x hx
  rcases mem_block.mp hx with ⟨h1, h2⟩
  have hj : S.max' hne - x < slope S := by omega
  have heq : S.max' hne - (S.max' hne - x) = x := by omega
  rw [← heq]
  exact hall (S.max' hne - x) hj

private lemma eq_block_of_card_eq_slope {S : Finset ℕ} (hne : S.Nonempty) (hpos : ∀ x ∈ S, 1 ≤ x)
    (hcard : S.card = slope S) :
    S = block (S.max' hne + 1 - slope S) (slope S) := by
  have hsub := block_subset_of_slope hne hpos
  have hc := card_block (S.max' hne + 1 - slope S) (slope S)
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- Predicate characterizing the exceptional pentagonal partitions (empty, or single consecutive block
    `{k, ..., 2k-1}` or `{k+1, ..., 2k}` for some `k ≥ 1`). -/
def IsPentagonal (S : Finset ℕ) : Prop :=
  S = ∅ ∨ ∃ k : ℕ, 1 ≤ k ∧ (S = block k k ∨ S = block (k + 1) k)

/-- Franklin's explicit 2-element Finset involution on non-pentagonal nonempty sets `S`. -/
noncomputable def franklinStep (S : Finset ℕ) : Finset ℕ :=
  if h : S.Nonempty then
    if S.min' h ≤ slope S then
      insert (S.max' h + 1) ((S.erase (S.min' h)).erase (S.max' h + 1 - S.min' h))
    else
      insert (slope S) (insert (S.max' h - slope S) (S.erase (S.max' h)))
  else ∅

/-- Core geometric characterization: on any nonempty non-pentagonal positive set `S`,
    `franklinStep S` preserves positivity, preserves sum, stays non-pentagonal,
    flips cardinality parity, and satisfies `franklinStep (franklinStep S) = S`! -/
theorem franklin_involution {n : ℕ} {S : Finset ℕ}
    (hS : IsDistSet n S) (hnp : ¬ IsPentagonal S) :
    IsDistSet n (franklinStep S) ∧
    ¬ IsPentagonal (franklinStep S) ∧
    (Even S.card ↔ Odd (franklinStep S).card) ∧
    franklinStep (franklinStep S) = S := by
  have hne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0; exact hnp (Or.inl h0)
  obtain ⟨hpos, hsum⟩ := hS
  set b := S.min' hne
  set M := S.max' hne
  set s := slope S
  obtain ⟨hs1, hsM, hall, hnot_s⟩ := slope_spec hne hpos
  have hb_in : b ∈ S := Finset.min'_mem S hne
  have hM_in : M ∈ S := Finset.max'_mem S hne
  have hb1 : 1 ≤ b := hpos b hb_in
  have hblk_sub : block (M + 1 - s) s ⊆ S := block_subset_of_slope hne hpos
  have hcard_ge_s : s ≤ S.card := by
    have := Finset.card_le_card hblk_sub
    rwa [card_block] at this
  have hb_le_top : b ≤ M + 1 - s := by
    have hmem : M + 1 - s ∈ S := hblk_sub (mem_block.mpr ⟨le_rfl, by omega⟩)
    exact Finset.min'_le S _ hmem
  by_cases hbs : b ≤ s
  · -- ===== MOVE A: b ≤ s =====
    have hstep_eq : franklinStep S = insert (M + 1) ((S.erase b).erase (M + 1 - b)) := by
      simp [franklinStep, hne, b, M, s, hbs]
    -- Key: b < M + 1 - b (equality would force b = s and S = block s s, pentagonal!)
    have hb_lt_m : b < M + 1 - b := by
      have hle : b ≤ M + 1 - b := by omega
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hbs_eq : b = s := by omega
      have hM_eq : M = 2 * s - 1 := by omega
      have hS_sub : S ⊆ block s s := by
        intro x hx
        have h1 : b ≤ x := Finset.min'_le S x hx
        have h2 : x ≤ M := Finset.le_max' S x hx
        exact mem_block.mpr ⟨by omega, by omega⟩
      have hblk_eq : block (M + 1 - s) s = block s s := by congr 1; omega
      have hS_eq : S = block s s := Finset.Subset.antisymm hS_sub (hblk_eq ▸ hblk_sub)
      exact hnp (Or.inr ⟨s, hs1, Or.inl hS_eq⟩)
    have hmb_in : M + 1 - b ∈ S := by
      have hj : b - 1 < s := by omega
      have heq : M - (b - 1) = M + 1 - b := by omega
      rw [← heq]
      exact hall (b - 1) hj
    have hmb_ne_b : M + 1 - b ≠ b := ne_of_gt hb_lt_m
    have hmb_in_eb : M + 1 - b ∈ S.erase b := Finset.mem_erase.mpr ⟨hmb_ne_b, hmb_in⟩
    have hM1_not : M + 1 ∉ (S.erase b).erase (M + 1 - b) := by
      intro hm
      have hmS : M + 1 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2
      have := Finset.le_max' S (M + 1) hmS
      omega
    set S' := franklinStep S
    have hS'_pos : ∀ x ∈ S', 1 ≤ x := by
      intro x hx
      rw [hstep_eq] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · omega
      · exact hpos x (Finset.mem_erase.mp (Finset.mem_erase.mp hx').2).2
    have hS'_sum : ∑ x ∈ S', x = n := by
      rw [hstep_eq, Finset.sum_insert hM1_not]
      have h1 := Finset.add_sum_erase (S.erase b) id hmb_in_eb
      have h2 := Finset.add_sum_erase S id hb_in
      dsimp only [id] at h1 h2
      omega
    have hS'_card : S'.card + 1 = S.card := by
      rw [hstep_eq, Finset.card_insert_of_notMem hM1_not,
          Finset.card_erase_of_mem hmb_in_eb, Finset.card_erase_of_mem hb_in]
      have hS2 : 2 ≤ S.card := by
        have hsub2 : ({b, M + 1 - b} : Finset ℕ) ⊆ S := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hb_in
          · rw [Finset.mem_singleton.mp hx']; exact hmb_in
        have := Finset.card_le_card hsub2
        rw [Finset.card_pair hmb_ne_b.symm] at this
        exact this
      omega
    have hS'_ne : S'.Nonempty := ⟨M + 1, hstep_eq ▸ Finset.mem_insert_self _ _⟩
    have hM'_eq : S'.max' hS'_ne = M + 1 := by
      refine le_antisymm ?_ (Finset.le_max' S' (M + 1) (hstep_eq ▸ Finset.mem_insert_self _ _))
      refine Finset.max'_le S' hS'_ne (M + 1) fun x hx => ?_
      rw [hstep_eq] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact le_rfl
      · have := Finset.le_max' S x (Finset.mem_erase.mp (Finset.mem_erase.mp hx').2).2
        omega
    have hb'_gt : b < S'.min' hS'_ne := by
      have hm : S'.min' hS'_ne ∈ insert (M + 1) ((S.erase b).erase (M + 1 - b)) :=
        hstep_eq ▸ Finset.min'_mem S' hS'_ne
      rcases Finset.mem_insert.mp hm with hEq | hm'
      · omega
      · have hne_b : S'.min' hS'_ne ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hm').2).1
        have hge_b : b ≤ S'.min' hS'_ne := Finset.min'_le S _ (Finset.mem_erase.mp (Finset.mem_erase.mp hm').2).2
        omega
    have hs'_eq : slope S' = b := by
      refine slope_eq_of_run hS'_ne hS'_pos (t := b) ?_ ?_
      · intro j hj
        rw [hM'_eq, hstep_eq]
        cases j with
        | zero => exact Finset.mem_insert_self _ _
        | succ j' =>
          refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩)
          · omega
          · omega
          · have heq : M + 1 - (j' + 1) = M - j' := by omega
            rw [heq]
            exact hall j' (by omega)
      · rw [hM'_eq, hstep_eq]
        intro hm
        rcases Finset.mem_insert.mp hm with hEq | hm'
        · omega
        · exact (Finset.mem_erase.mp hm').1 rfl
    have hS'_np : ¬ IsPentagonal S' := by
      rintro (h0 | ⟨k, hk1, hS'k | hS'k⟩)
      · exact hS'_ne.ne_empty h0
      · -- S' = block k k ⇒ min' = k and max' = 2k - 1 and slope = k, impossible since slope = b < min'!
        have hmin_k : S'.min' hS'_ne = k := by
          refine le_antisymm (Finset.min'_le S' k (hS'k ▸ mem_block.mpr ⟨le_rfl, by omega⟩)) ?_
          have hm : S'.min' hS'_ne ∈ block k k := hS'k ▸ Finset.min'_mem S' hS'_ne
          exact (mem_block.mp hm).1
        have hmax_k : S'.max' hS'_ne = 2 * k - 1 := by
          refine le_antisymm ?_ (Finset.le_max' S' (2 * k - 1) (hS'k ▸ mem_block.mpr ⟨by omega, by omega⟩))
          refine Finset.max'_le S' hS'_ne (2 * k - 1) fun x hx => ?_
          rw [hS'k] at hx; have := (mem_block.mp hx).2; omega
        have hsl_k : slope S' = k := by
          refine slope_eq_of_run hS'_ne hS'_pos (t := k) ?_ ?_
          · intro j hj; rw [hmax_k, hS'k]; exact mem_block.mpr ⟨by omega, by omega⟩
          · rw [hmax_k, hS'k, mem_block]; omega
        omega
      · -- S' = block (k + 1) k ⇒ max' = 2k, slope = k = b, S'.card = k, so S.card = k + 1, M = 2k - 1, b = k:
        -- Impossible since S ⊆ [k, 2k - 1] has card ≤ k!
        have hmax_k : S'.max' hS'_ne = 2 * k := by
          refine le_antisymm ?_ (Finset.le_max' S' (2 * k) (hS'k ▸ mem_block.mpr ⟨by omega, by omega⟩))
          refine Finset.max'_le S' hS'_ne (2 * k) fun x hx => ?_
          rw [hS'k] at hx; have := (mem_block.mp hx).2; omega
        have hsl_k : slope S' = k := by
          refine slope_eq_of_run hS'_ne hS'_pos (t := k) ?_ ?_
          · intro j hj; rw [hmax_k, hS'k]; exact mem_block.mpr ⟨by omega, by omega⟩
          · rw [hmax_k, hS'k, mem_block]; omega
        have hS'_c : S'.card = k := by rw [hS'k, card_block]
        have hS_sub : S ⊆ block k k := by
          intro x hx
          have h1 : b ≤ x := Finset.min'_le S x hx
          have h2 : x ≤ M := Finset.le_max' S x hx
          exact mem_block.mpr ⟨by omega, by omega⟩
        have hle := Finset.card_le_card hS_sub
        rw [card_block] at hle
        omega
    have hinv : franklinStep S' = S := by
      have hnot_le : ¬ S'.min' hS'_ne ≤ slope S' := by omega
      unfold franklinStep
      simp only [hS'_ne, ↓reduceDIte, hnot_le, ↓reduceIte]
      rw [hM'_eq, hs'_eq, hstep_eq]
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | rfl | ⟨hxM1, hxEq | ⟨hxmb, hxb, hxS⟩⟩)
        · exact hb_in
        · exact hmb_in
        · exact (hxM1 hxEq).elim
        · exact hxS
      · intro hxS
        by_cases hxb : x = b
        · left; exact hxb
        · by_cases hxmb : x = M + 1 - b
          · right; left; exact hxmb
          · right; right
            have hxM : x ≤ M := Finset.le_max' S x hxS
            exact ⟨by omega, Or.inr ⟨hxmb, hxb, hxS⟩⟩
    have hpar : Even S.card ↔ Odd S'.card := by
      rw [← hS'_card, Nat.even_add_one, Nat.not_even_iff_odd]
    exact ⟨⟨hS'_pos, hS'_sum⟩, hS'_np, hpar, hinv⟩
  · -- ===== MOVE B: s < b =====
    have hsb : s < b := not_le.mp hbs
    have hstep_eq : franklinStep S = insert s (insert (M - s) (S.erase M)) := by
      simp [franklinStep, hne, b, M, s, hbs]
    -- Key: s < M - s (equality would force b = s + 1 and S = block (s + 1) s, pentagonal!)
    have hs_lt_ms : s < M - s := by
      have hle : s ≤ M - s := by omega
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hb_eq : b = s + 1 := by omega
      have hM_eq : M = 2 * s := by omega
      have hS_sub : S ⊆ block (s + 1) s := by
        intro x hx
        have h1 : b ≤ x := Finset.min'_le S x hx
        have h2 : x ≤ M := Finset.le_max' S x hx
        exact mem_block.mpr ⟨by omega, by omega⟩
      have hblk_eq : block (M + 1 - s) s = block (s + 1) s := by congr 1; omega
      have hS_eq : S = block (s + 1) s := Finset.Subset.antisymm hS_sub (hblk_eq ▸ hblk_sub)
      exact hnp (Or.inr ⟨s, hs1, Or.inr hS_eq⟩)
    have hms_not_S : M - s ∉ S := hnot_s
    have hms_not_eM : M - s ∉ S.erase M := fun h => hms_not_S (Finset.mem_erase.mp h).2
    have hs_not_S : s ∉ S := fun h => by have := Finset.min'_le S s h; omega
    have hs_not_ins : s ∉ insert (M - s) (S.erase M) := by
      intro h
      rcases Finset.mem_insert.mp h with hEq | h'
      · omega
      · exact hs_not_S (Finset.mem_erase.mp h').2
    set S' := franklinStep S
    have hS'_pos : ∀ x ∈ S', 1 ≤ x := by
      intro x hx
      rw [hstep_eq] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact hs1
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · omega
        · exact hpos x (Finset.mem_erase.mp hx2).2
    have hS'_sum : ∑ x ∈ S', x = n := by
      rw [hstep_eq, Finset.sum_insert hs_not_ins, Finset.sum_insert hms_not_eM]
      have h1 := Finset.add_sum_erase S id hM_in
      dsimp only [id] at h1
      omega
    have hS'_card : S'.card = S.card + 1 := by
      rw [hstep_eq, Finset.card_insert_of_notMem hs_not_ins, Finset.card_insert_of_notMem hms_not_eM,
          Finset.card_erase_of_mem hM_in]
      have hS1 : 1 ≤ S.card := Finset.card_pos.mpr hne
      omega
    have hS'_ne : S'.Nonempty := ⟨s, hstep_eq ▸ Finset.mem_insert_self _ _⟩
    have hb'_eq : S'.min' hS'_ne = s := by
      refine le_antisymm (Finset.min'_le S' s (hstep_eq ▸ Finset.mem_insert_self _ _)) ?_
      refine Finset.le_min' S' hS'_ne s fun x hx => ?_
      rw [hstep_eq] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact le_rfl
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · omega
        · have := Finset.min'_le S x (Finset.mem_erase.mp hx2).2
          omega
    have hM1_in_S' : M - 1 ∈ S' := by
      rw [hstep_eq]
      by_cases hs_one : s = 1
      · rw [hs_one]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega, ?_⟩))
        exact hall 1 (by omega)
    have hM'_eq : S'.max' hS'_ne = M - 1 := by
      refine le_antisymm ?_ (Finset.le_max' S' (M - 1) hM1_in_S')
      refine Finset.max'_le S' hS'_ne (M - 1) fun x hx => ?_
      rw [hstep_eq] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · omega
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · omega
        · have hneM : x ≠ M := (Finset.mem_erase.mp hx2).1
          have hleM : x ≤ M := Finset.le_max' S x (Finset.mem_erase.mp hx2).2
          omega
    have hs'_ge : s ≤ slope S' := by
      by_contra hlt
      have hlt' : slope S' < s := not_le.mp hlt
      obtain ⟨_, _, _, hnot'⟩ := slope_spec hS'_ne hS'_pos
      rw [hM'_eq] at hnot'
      have hmem : M - 1 - slope S' ∈ insert s (insert (M - s) (S.erase M)) := by
        by_cases hlast : slope S' + 1 = s
        · have heq : M - 1 - slope S' = M - s := by omega
          rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega, ?_⟩))
          have heq : M - 1 - slope S' = M - (slope S' + 1) := by omega
          rw [heq]
          exact hall (slope S' + 1) (by omega)
      exact hnot' (hstep_eq.symm ▸ hmem)
    have hS'_np : ¬ IsPentagonal S' := by
      rintro (h0 | ⟨k, hk1, hS'k | hS'k⟩)
      · exact hS'_ne.ne_empty h0
      · -- S' = block k k ⇒ min' = k = s, max' = 2k - 1 = M - 1 ⇒ M = 2s, S'.card = s = S.card + 1, impossible since s ≤ S.card!
        have hmin_k : S'.min' hS'_ne = k := by
          refine le_antisymm (Finset.min'_le S' k (hS'k ▸ mem_block.mpr ⟨le_rfl, by omega⟩)) ?_
          have hm : S'.min' hS'_ne ∈ block k k := hS'k ▸ Finset.min'_mem S' hS'_ne
          exact (mem_block.mp hm).1
        have hS'_c : S'.card = k := by rw [hS'k, card_block]
        omega
      · -- S' = block (k + 1) k ⇒ min' = k + 1, slope = k, impossible since min' = s ≤ slope!
        have hmin_k : S'.min' hS'_ne = k + 1 := by
          refine le_antisymm (Finset.min'_le S' (k + 1) (hS'k ▸ mem_block.mpr ⟨le_rfl, by omega⟩)) ?_
          have hm : S'.min' hS'_ne ∈ block (k + 1) k := hS'k ▸ Finset.min'_mem S' hS'_ne
          exact (mem_block.mp hm).1
        have hmax_k : S'.max' hS'_ne = 2 * k := by
          refine le_antisymm ?_ (Finset.le_max' S' (2 * k) (hS'k ▸ mem_block.mpr ⟨by omega, by omega⟩))
          refine Finset.max'_le S' hS'_ne (2 * k) fun x hx => ?_
          rw [hS'k] at hx; have := (mem_block.mp hx).2; omega
        have hsl_k : slope S' = k := by
          refine slope_eq_of_run hS'_ne hS'_pos (t := k) ?_ ?_
          · intro j hj; rw [hmax_k, hS'k]; exact mem_block.mpr ⟨by omega, by omega⟩
          · rw [hmax_k, hS'k, mem_block]; omega
        omega
    have hinv : franklinStep S' = S := by
      have hle' : S'.min' hS'_ne ≤ slope S' := by omega
      unfold franklinStep
      simp only [hS'_ne, ↓reduceDIte, hle', ↓reduceIte]
      rw [hb'_eq, hM'_eq]
      have hM11 : M - 1 + 1 = M := by omega
      rw [hM11, hstep_eq]
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hxms, hxs, hxEq1 | hxEq2 | ⟨_, hxS⟩⟩)
        · exact hM_in
        · exact (hxs hxEq1).elim
        · exact (hxms hxEq2).elim
        · exact hxS
      · intro hxS
        by_cases hxM : x = M
        · left; exact hxM
        · right
          have hxs : x ≠ s := fun h => hs_not_S (h ▸ hxS)
          have hxms : x ≠ M - s := fun h => hms_not_S (h ▸ hxS)
          exact ⟨hxms, hxs, Or.inr (Or.inr ⟨hxM, hxS⟩)⟩
    have hpar : Even S.card ↔ Odd S'.card := by
      rw [hS'_card, Nat.odd_add_one, Nat.not_odd_iff_even]
    exact ⟨⟨hS'_pos, hS'_sum⟩, hS'_np, hpar, hinv⟩

/-! ### Uniqueness of Pentagonal Partitions and Strict Monotonicity of Pentagonal Numbers -/

private lemma pentNeg_sum (k : ℕ) : ∑ x ∈ block k k, x = pentNeg k := by
  have h := sum_block k k
  unfold pentNeg
  have hmul : k * (2 * k + k - 1) = k * (3 * k - 1) := by congr 1; omega
  rw [hmul] at h
  omega

private lemma pentPos_sum (k : ℕ) : ∑ x ∈ block (k + 1) k, x = pentPos k := by
  have h := sum_block (k + 1) k
  unfold pentPos
  have hmul : k * (2 * (k + 1) + k - 1) = k * (3 * k + 1) := by congr 1; omega
  rw [hmul] at h
  omega

private lemma two_mul_pentNeg (k : ℕ) : 2 * pentNeg k = k * (3 * k - 1) := by
  unfold pentNeg
  have hev : Even (k * (3 * k - 1)) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (3 * (m + m) - 1), by ring⟩
    · refine ⟨(2 * m + 1) * (3 * m + 1), ?_⟩
      have h1 : 3 * (2 * m + 1) - 1 = 2 * (3 * m + 1) := by omega
      rw [h1]; ring
  rcases hev with ⟨m, hm⟩
  omega

private lemma two_mul_pentPos (k : ℕ) : 2 * pentPos k = k * (3 * k + 1) := by
  unfold pentPos
  have hev : Even (k * (3 * k + 1)) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (3 * (m + m) + 1), by ring⟩
    · refine ⟨(2 * m + 1) * (3 * m + 2), ?_⟩
      have h1 : 3 * (2 * m + 1) + 1 = 2 * (3 * m + 2) := by omega
      rw [h1]; ring
  rcases hev with ⟨m, hm⟩
  omega

private lemma pent_strict_order {k : ℕ} (hk : 1 ≤ k) :
    0 < pentNeg k ∧ pentNeg k < pentPos k ∧ pentPos k < pentNeg (k + 1) := by
  have h1 := two_mul_pentNeg k
  have h2 := two_mul_pentPos k
  have h3 := two_mul_pentNeg (k + 1)
  have ha : 3 * k - 1 + 1 = 3 * k := by omega
  have hb : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
  rw [hb] at h3
  have hk1 : k * (3 * k - 1) + k = 3 * k * k := by
    calc k * (3 * k - 1) + k = k * ((3 * k - 1) + 1) := by ring
      _ = k * (3 * k) := by rw [ha]
      _ = 3 * k * k := by ring
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

private lemma pentNeg_lt_of_lt {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (hlt : k₁ < k₂) :
    pentPos k₁ < pentNeg k₂ := by
  have hstep : ∀ d : ℕ, pentPos k₁ < pentNeg (k₁ + 1 + d) := by
    intro d
    induction d with
    | zero => exact (pent_strict_order h1).2.2
    | succ d ih =>
      have hnext := pent_strict_order (show 1 ≤ k₁ + 1 + d by omega)
      have heq : k₁ + 1 + (d + 1) = (k₁ + 1 + d) + 1 := by omega
      rw [heq]
      exact lt_trans ih (lt_trans hnext.2.1 hnext.2.2)
  have hk2 : k₂ = k₁ + 1 + (k₂ - k₁ - 1) := by omega
  rw [hk2]
  exact hstep (k₂ - k₁ - 1)

private lemma pent_index_unique {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂)
    (heq : pentNeg k₁ = pentNeg k₂ ∨ pentNeg k₁ = pentPos k₂ ∨
           pentPos k₁ = pentNeg k₂ ∨ pentPos k₁ = pentPos k₂) :
    k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt_pn := pentNeg_lt_of_lt h1 hlt
    have ho1 := pent_strict_order h1
    have ho2 := pent_strict_order h2
    omega
  · have hlt_pn := pentNeg_lt_of_lt h2 hgt
    have ho1 := pent_strict_order h1
    have ho2 := pent_strict_order h2
    omega

/-- Lift `S : Finset (Fin (n + 1))` to `Finset ℕ` and back. -/
private def toNatSet {n : ℕ} (S : Finset (Fin (n + 1))) : Finset ℕ := S.image Fin.val

private lemma toNatSet_card {n : ℕ} (S : Finset (Fin (n + 1))) : (toNatSet S).card = S.card :=
  Finset.card_image_of_injective S Fin.val_injective

private lemma toNatSet_sum {n : ℕ} (S : Finset (Fin (n + 1))) :
    ∑ x ∈ toNatSet S, x = ∑ x ∈ S, x.val :=
  Finset.sum_image fun _ _ _ _ h => Fin.val_injective h

private lemma toNatSet_injective {n : ℕ} : Function.Injective (@toNatSet n) := by
  intro S₁ S₂ h
  ext x
  have hx : x.val ∈ toNatSet S₁ ↔ x.val ∈ toNatSet S₂ := by rw [h]
  simp only [toNatSet, Finset.mem_image, Fin.val_inj, exists_eq_right] at hx
  exact hx

private def ofDistSet {n : ℕ} (S : Finset ℕ) (hS : IsDistSet n S) : DistPart n :=
  ⟨S.attach.image fun x => ⟨x.1, by
      have hle : x.1 ≤ n := by
        calc x.1 ≤ ∑ y ∈ S, y := Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) x.2
          _ = n := hS.2
      omega⟩,
   by
     refine ⟨?_, ?_⟩
     · intro x hx
       rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
       exact hS.1 y.1 y.2
     · rw [Finset.sum_image]
       · exact (Finset.sum_attach S (fun x => x)).trans hS.2
       · intro a _ b _ hab
         exact Subtype.ext (congrArg Fin.val hab)⟩

private lemma toNatSet_ofDistSet {n : ℕ} (S : Finset ℕ) (hS : IsDistSet n S) :
    toNatSet (ofDistSet S hS).1 = S := by
  ext x
  unfold toNatSet ofDistSet
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ha
  · intro hx
    have hle : x ≤ n := by
      calc x ≤ ∑ y ∈ S, y := Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
        _ = n := hS.2
    exact ⟨⟨x, by omega⟩, ⟨x, hx, rfl⟩, rfl⟩

/-- **Euler's Pentagonal Number Theorem (1750)** (proved 100% from scratch via Franklin's involution):
    For every `n : ℕ`, the difference between the number of distinct-part partitions of `n` into
    an even number of parts and an odd number of parts equals `pentagonalSign n`
    (`1` at `0`, `(-1)^k` at `k(3k ± 1)/2`, and `0` otherwise). -/
theorem euler_pentagonal_number_theorem (n : ℕ) :
    (Fintype.card (EvenDistPart n) : ℤ) - (Fintype.card (OddDistPart n) : ℤ) = pentagonalSign n := by
  classical
  -- Split EvenDistPart n and OddDistPart n into NonPentagonal and Pentagonal subsets!
  let E_all : Finset (DistPart n) := Finset.univ.filter fun P => Even P.1.card
  let O_all : Finset (DistPart n) := Finset.univ.filter fun P => Odd P.1.card
  have hE_card : Fintype.card (EvenDistPart n) = E_all.card := by
    have e : EvenDistPart n ≃ { P : DistPart n // P ∈ E_all } :=
      Equiv.subtypeEquivRight fun P => by simp [E_all]
    rw [Fintype.card_congr e, Fintype.card_coe]
  have hO_card : Fintype.card (OddDistPart n) = O_all.card := by
    have e : OddDistPart n ≃ { P : DistPart n // P ∈ O_all } :=
      Equiv.subtypeEquivRight fun P => by simp [O_all]
    rw [Fintype.card_congr e, Fintype.card_coe]
  let E_np := E_all.filter fun P => ¬ IsPentagonal (toNatSet P.1)
  let O_np := O_all.filter fun P => ¬ IsPentagonal (toNatSet P.1)
  let E_p := E_all.filter fun P => IsPentagonal (toNatSet P.1)
  let O_p := O_all.filter fun P => IsPentagonal (toNatSet P.1)
  have hE_split : E_all.card = E_np.card + E_p.card := by
    have hd : Disjoint E_np E_p := Finset.disjoint_left.mpr fun P h1 h2 =>
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hu : E_np ∪ E_p = E_all := by
      ext P; simp only [E_np, E_p, Finset.mem_union, Finset.mem_filter]
      by_cases hp : IsPentagonal (toNatSet P.1) <;> simp [hp]
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hO_split : O_all.card = O_np.card + O_p.card := by
    have hd : Disjoint O_np O_p := Finset.disjoint_left.mpr fun P h1 h2 =>
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hu : O_np ∪ O_p = O_all := by
      ext P; simp only [O_np, O_p, Finset.mem_union, Finset.mem_filter]
      by_cases hp : IsPentagonal (toNatSet P.1) <;> simp [hp]
    rw [← hu, Finset.card_union_of_disjoint hd]
  -- Step 1: Franklin's involution gives E_np.card = O_np.card!
  have hnp_eq : E_np.card = O_np.card := by
    have hdist : ∀ P : DistPart n, IsDistSet n (toNatSet P.1) := fun P =>
      ⟨fun x hx => by
         rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
         exact P.2.1 y hy,
       (toNatSet_sum P.1).trans P.2.2⟩
    let φ : { P : DistPart n // P ∈ E_np } → { P : DistPart n // P ∈ O_np } := fun P =>
      have hnp : ¬ IsPentagonal (toNatSet P.1.1) := (Finset.mem_filter.mp P.2).2
      have hres := franklin_involution (hdist P.1) hnp
      let Q := ofDistSet (franklinStep (toNatSet P.1.1)) hres.1
      ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ Q, by
        have hce : Even P.1.1.card := (Finset.mem_filter.mp (Finset.mem_filter.mp P.2).1).2
        rw [← toNatSet_card P.1.1] at hce
        have hco : Odd (franklinStep (toNatSet P.1.1)).card := hres.2.2.1.mp hce
        rwa [← toNatSet_card Q.1, toNatSet_ofDistSet]⟩,
        by rw [toNatSet_ofDistSet]; exact hres.2.1⟩⟩
    let ψ : { P : DistPart n // P ∈ O_np } → { P : DistPart n // P ∈ E_np } := fun Q =>
      have hnp : ¬ IsPentagonal (toNatSet Q.1.1) := (Finset.mem_filter.mp Q.2).2
      have hres := franklin_involution (hdist Q.1) hnp
      let P := ofDistSet (franklinStep (toNatSet Q.1.1)) hres.1
      ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ P, by
        have hco : Odd Q.1.1.card := (Finset.mem_filter.mp (Finset.mem_filter.mp Q.2).1).2
        have hres2 := franklin_involution hres.1 hres.2.1
        rw [hres.2.2.2] at hres2
        rw [← toNatSet_card Q.1.1] at hco
        have hce : Even (franklinStep (toNatSet Q.1.1)).card := hres2.2.2.1.mpr hco
        rwa [← toNatSet_card P.1, toNatSet_ofDistSet]⟩,
        by rw [toNatSet_ofDistSet]; exact hres.2.1⟩⟩
    have e : { P : DistPart n // P ∈ E_np } ≃ { P : DistPart n // P ∈ O_np } :=
      { toFun := φ
        invFun := ψ
        left_inv := fun P => by
          apply Subtype.ext; apply Subtype.ext
          apply toNatSet_injective
          have hnp := (Finset.mem_filter.mp P.2).2
          have hres := franklin_involution (hdist P.1) hnp
          dsimp only [φ, ψ]
          rw [toNatSet_ofDistSet, toNatSet_ofDistSet, hres.2.2.2]
        right_inv := fun Q => by
          apply Subtype.ext; apply Subtype.ext
          apply toNatSet_injective
          have hnp := (Finset.mem_filter.mp Q.2).2
          have hres := franklin_involution (hdist Q.1) hnp
          dsimp only [φ, ψ]
          rw [toNatSet_ofDistSet, toNatSet_ofDistSet, hres.2.2.2] }
    have hc := Fintype.card_congr e
    rwa [Fintype.card_coe, Fintype.card_coe] at hc
  -- Step 2: Evaluate (E_p.card : ℤ) - (O_p.card : ℤ) = pentagonalSign n!
  rw [hE_card, hO_card, hE_split, hO_split, hnp_eq]
  have hcancel : ((O_np.card + E_p.card : ℕ) : ℤ) - ((O_np.card + O_p.card : ℕ) : ℤ) =
      (E_p.card : ℤ) - (O_p.card : ℤ) := by push_cast; ring
  rw [hcancel]
  -- Helper: classify all pentagonal elements P of DistPart n
  by_cases hn0 : n = 0
  · subst hn0
    simp only [pentagonalSign, ↓reduceIte]
    have hE1 : E_p.card = 1 := by
      let P0 : DistPart 0 := ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim, rfl⟩
      have hEq : E_p = {P0} := by
        ext P
        simp only [E_p, E_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, _⟩
          apply Subtype.ext
          ext x
          simp only [P0, Finset.notMem_empty, iff_false]
          intro hx
          have h1 := P.2.1 x hx
          have hle : x.val ≤ 0 := by
            calc x.val ≤ ∑ y ∈ P.1, y.val :=
                  Finset.single_le_sum (f := fun y : Fin (0 + 1) => y.val) (fun _ _ => Nat.zero_le _) hx
              _ = 0 := P.2.2
          omega
        · rintro rfl
          exact ⟨by simp [P0], Or.inl (by simp [P0, toNatSet])⟩
      rw [hEq, Finset.card_singleton]
    have hO0 : O_p.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro P hP
      have hodd : Odd P.1.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2
      have hP0 : P.1 = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        have h1 := P.2.1 x hx
        have hle : x.val ≤ 0 := by
          calc x.val ≤ ∑ y ∈ P.1, y.val :=
                Finset.single_le_sum (f := fun y : Fin (0 + 1) => y.val) (fun _ _ => Nat.zero_le _) hx
            _ = 0 := P.2.2
        omega
      rw [hP0] at hodd
      exact Nat.not_odd_zero hodd
    rw [hE1, hO0]; norm_num
  · by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ (n = pentNeg k ∨ n = pentPos k)
    · have hps : pentagonalSign n = (-1 : ℤ) ^ (Classical.choose hex) := by
        unfold pentagonalSign
        simp only [hn0, ↓reduceIte, hex, ↓reduceDIte]
      rw [hps]
      set k := Classical.choose hex
      obtain ⟨hk1, hk_eq⟩ := Classical.choose_spec hex
      have htarget : ∃ S₀ : Finset ℕ, IsDistSet n S₀ ∧ IsPentagonal S₀ ∧ S₀.card = k ∧
          ∀ S : Finset ℕ, IsDistSet n S → IsPentagonal S → S = S₀ := by
        rcases hk_eq with hneg | hpos_eq
        · refine ⟨block k k, ⟨fun x hx => by have := (mem_block.mp hx).1; omega, (pentNeg_sum k).trans hneg.symm⟩,
            Or.inr ⟨k, hk1, Or.inl rfl⟩, card_block k k, fun S hSn hSp => ?_⟩
          rcases hSp with rfl | ⟨j, hj1, rfl | rfl⟩
          · simp [IsDistSet] at hSn; exact (hn0 hSn.symm).elim
          · have hsum_j : pentNeg j = n := (pentNeg_sum j).symm.trans hSn.2
            have hjk : j = k := pent_index_unique hj1 hk1 (Or.inl (hsum_j.trans hneg))
            rw [hjk]
          · have hsum_j : pentPos j = n := (pentPos_sum j).symm.trans hSn.2
            have hjk : j = k := pent_index_unique hj1 hk1 (Or.inr (Or.inr (Or.inl (hsum_j.trans hneg))))
            rw [hjk] at hsum_j
            exact absurd (hsum_j.trans hneg) (ne_of_gt (pent_strict_order hk1).2.1)
        · refine ⟨block (k + 1) k, ⟨fun x hx => by have := (mem_block.mp hx).1; omega, (pentPos_sum k).trans hpos_eq.symm⟩,
            Or.inr ⟨k, hk1, Or.inr rfl⟩, card_block (k + 1) k, fun S hSn hSp => ?_⟩
          rcases hSp with rfl | ⟨j, hj1, rfl | rfl⟩
          · simp [IsDistSet] at hSn; exact (hn0 hSn.symm).elim
          · have hsum_j : pentNeg j = n := (pentNeg_sum j).symm.trans hSn.2
            have hjk : j = k := pent_index_unique hj1 hk1 (Or.inr (Or.inl (hsum_j.trans hpos_eq)))
            rw [hjk] at hsum_j
            exact absurd (hsum_j.trans hpos_eq) (ne_of_lt (pent_strict_order hk1).2.1)
          · have hsum_j : pentPos j = n := (pentPos_sum j).symm.trans hSn.2
            have hjk : j = k := pent_index_unique hj1 hk1 (Or.inr (Or.inr (Or.inr (hsum_j.trans hpos_eq))))
            rw [hjk]
      obtain ⟨S₀, hS₀_d, hS₀_p, hS₀_c, hS₀_uniq⟩ := htarget
      let P₀ := ofDistSet S₀ hS₀_d
      have hP₀_card : P₀.1.card = k := by rw [← toNatSet_card P₀.1, toNatSet_ofDistSet, hS₀_c]
      have huniq_P : ∀ P : DistPart n, IsPentagonal (toNatSet P.1) → P = P₀ := by
        intro P hPp
        apply Subtype.ext
        apply toNatSet_injective
        rw [toNatSet_ofDistSet]
        exact hS₀_uniq (toNatSet P.1)
          ⟨fun x hx => by rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩; exact P.2.1 y hy,
           (toNatSet_sum P.1).trans P.2.2⟩ hPp
      rcases Nat.even_or_odd k with hk_ev | hk_odd
      · have hE1 : E_p = {P₀} := by
          ext P
          simp only [E_p, E_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hPp⟩; exact huniq_P P hPp
          · rintro rfl; exact ⟨hP₀_card ▸ hk_ev, by rw [toNatSet_ofDistSet]; exact hS₀_p⟩
        have hO0 : O_p = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro P hP
          have hPp := (Finset.mem_filter.mp hP).2
          have hPo := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2
          rw [huniq_P P hPp, hP₀_card] at hPo
          exact (Nat.not_odd_iff_even.mpr hk_ev) hPo
        rw [hE1, hO0, Finset.card_singleton, Finset.card_empty, Even.neg_one_pow hk_ev]
        norm_num
      · have hE0 : E_p = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro P hP
          have hPp := (Finset.mem_filter.mp hP).2
          have hPe := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2
          rw [huniq_P P hPp, hP₀_card] at hPe
          exact (Nat.not_even_iff_odd.mpr hk_odd) hPe
        have hO1 : O_p = {P₀} := by
          ext P
          simp only [O_p, O_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hPp⟩; exact huniq_P P hPp
          · rintro rfl; exact ⟨hP₀_card ▸ hk_odd, by rw [toNatSet_ofDistSet]; exact hS₀_p⟩
        rw [hE0, hO1, Finset.card_empty, Finset.card_singleton, Odd.neg_one_pow hk_odd]
        norm_num
    · -- Neither 0 nor pentagonal: BOTH E_p and O_p are empty!
      have hps : pentagonalSign n = 0 := by
        dsimp only [pentagonalSign]
        simp only [hn0, ↓reduceIte, hex, ↓reduceDIte]
      rw [hps]
      have hnone : ∀ P : DistPart n, ¬ IsPentagonal (toNatSet P.1) := by
        intro P hPp
        have hsumP : ∑ x ∈ toNatSet P.1, x = n := (toNatSet_sum P.1).trans P.2.2
        rcases hPp with h0 | ⟨k, hk1, hblk | hblk⟩
        · rw [h0] at hsumP; simp at hsumP; exact hn0 hsumP.symm
        · rw [hblk, pentNeg_sum] at hsumP; exact hex ⟨k, hk1, Or.inl hsumP.symm⟩
        · rw [hblk, pentPos_sum] at hsumP; exact hex ⟨k, hk1, Or.inr hsumP.symm⟩
      have hE0 : E_p = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun P hP => hnone P (Finset.mem_filter.mp hP).2
      have hO0 : O_p = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun P hP => hnone P (Finset.mem_filter.mp hP).2
      rw [hE0, hO0, Finset.card_empty]
      norm_num

end EulerPentagonalFranklin
