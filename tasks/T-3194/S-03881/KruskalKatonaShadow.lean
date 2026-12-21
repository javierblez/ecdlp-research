import Mathlib

/-!
# The Kruskal–Katona Shadow Theorem (1963 / 1968) & Lovász's Binomial Form (1979)

A 100%-from-scratch Lean 4 + Mathlib formalization of extremal set shadow theory via
left-compression (shifting) and cascade binomial decomposition:

1. **Lower Shadow & Left-Shifting Compression (`S_{i, j}`)** (`card_shift`, `uniform_shift`,
   `shadow_shift_subset`, `exists_leftShifted_compression`): Shifting preserves cardinality and
   `k`-uniformity, weakly decreases the lower shadow (`∂(S_{i,j} 𝒜) ⊆ S_{i,j}(∂𝒜)`), and
   terminates by strict weight descent to a left-shifted family with no larger shadow.
2. **Left-Shifted Decomposition Lemma (Frankl 1984)** (`leftShifted_split`): Every left-shifted
   `k`-uniform family splits at element `0` into `ℬ₀` (`(k-1)`-uniform) and `ℬ₁` (`k`-uniform)
   satisfying `|ℬ| = |ℬ₀| + |ℬ₁|`, `∂ℬ₁ ⊆ ℬ₀`, and `|∂ℬ| ≥ |ℬ₀| + |∂ℬ₀|`.
3. **Exact Cascade Shadow Function & Colex Initial Segments** (`cascadeShadow`,
   `cascadeShadow_mono`, `cascadeShadow_split_le`, `colexInit`, `card_shadow_colexInit`):
   Exact `k`-binomial cascade representation, monotonicity, Frankl–Katona split inequality,
   and explicit construction of colexicographic initial segments achieving exact equality.
4. **Exact Kruskal–Katona Shadow Theorem (1963 / 1968)** (`kruskal_katona_cascade`,
   `kruskal_katona_colex_optimal`): Every `k`-uniform family `𝒜` satisfies
   `cascadeShadow k |𝒜| ≤ |∂𝒜|` and `|∂(colexInit k |𝒜|)| ≤ |∂𝒜|`.
5. **Lovász's Real-Binomial Shadow Theorem (1979) & Iterated Shadows** (`lovasz_shadow_theorem`,
   `lovasz_iterated_shadow`): For every real `x ≥ k`, `realChoose x k ≤ |𝒜|` implies
   `realChoose x (k - 1) ≤ |∂𝒜|`, and inductively `realChoose x (k - r) ≤ |∂^r 𝒜|`.
-/

namespace KruskalKatonaShadow

/-! ## Section 1: Lower Shadow & Left-Shifting Compression -/

/-- Lower shadow `∂𝒜 = {A \ {x} | A ∈ 𝒜, x ∈ A}` of a finite family of finite sets of naturals. -/
def shadow (𝒜 : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  𝒜.biUnion fun A => A.image (fun x => A.erase x)

/-- `𝒜` is `k`-uniform iff every set in `𝒜` has cardinality `k`. -/
def IsUniform (k : ℕ) (𝒜 : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ 𝒜, A.card = k

lemma mem_shadow_iff {𝒜 : Finset (Finset ℕ)} {B : Finset ℕ} :
    B ∈ shadow 𝒜 ↔ ∃ A ∈ 𝒜, ∃ x ∈ A, A.erase x = B := by
  simp [shadow]

lemma shadow_uniform {k : ℕ} {𝒜 : Finset (Finset ℕ)} (hU : IsUniform (k + 1) 𝒜) :
    IsUniform k (shadow 𝒜) := by
  intro B hB
  rcases mem_shadow_iff.mp hB with ⟨A, hA, x, hx, rfl⟩
  rw [Finset.card_erase_of_mem hx, hU A hA]
  omega

/-- Single-set `(i, j)`-shift: replace `j` by `i` when `j ∈ A` and `i ∉ A`. -/
def shiftSet (i j : ℕ) (A : Finset ℕ) : Finset ℕ :=
  if j ∈ A ∧ i ∉ A then insert i (A.erase j) else A

/-- Family `(i, j)`-compression `S_{i, j}(𝒜)`. -/
def shiftFamily (i j : ℕ) (𝒜 : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  𝒜.image fun A => if shiftSet i j A ∉ 𝒜 then shiftSet i j A else A

/-- A family `𝒜` is left-shifted iff for all `i < j`, `A ∈ 𝒜`, `j ∈ A`, `i ∉ A`,
    we already have `insert i (A.erase j) ∈ 𝒜`. -/
def IsLeftShifted (𝒜 : Finset (Finset ℕ)) : Prop :=
  ∀ i j : ℕ, i < j → ∀ A ∈ 𝒜, j ∈ A → i ∉ A → insert i (A.erase j) ∈ 𝒜

lemma card_shiftSet (i j : ℕ) (A : Finset ℕ) : (shiftSet i j A).card = A.card := by
  unfold shiftSet
  split_ifs with h
  · have hi_not : i ∉ A.erase j := fun hi => h.2 (Finset.mem_of_mem_erase hi)
    rw [Finset.card_insert_of_notMem hi_not, Finset.card_erase_of_mem h.1]
    have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨j, h.1⟩
    omega
  · rfl

lemma shiftSet_mem_of_ne {i j : ℕ} {A : Finset ℕ} (h : shiftSet i j A ≠ A) :
    j ∈ A ∧ i ∉ A ∧ shiftSet i j A = insert i (A.erase j) := by
  unfold shiftSet at h ⊢
  split_ifs at h ⊢ with hc
  · exact ⟨hc.1, hc.2, rfl⟩
  · exact (h rfl).elim

lemma shiftSet_involutive_recover {i j : ℕ} {A : Finset ℕ} (hj : j ∈ A) (hi : i ∉ A) (hij : i ≠ j) :
    insert j ((insert i (A.erase j)).erase i) = A := by
  have hi_not : i ∉ A.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  rw [Finset.erase_insert hi_not, Finset.insert_erase hj]

lemma card_shiftFamily (i j : ℕ) (hij : i ≠ j) (𝒜 : Finset (Finset ℕ)) :
    (shiftFamily i j 𝒜).card = 𝒜.card := by
  unfold shiftFamily
  apply Finset.card_image_of_injOn
  intro A hA B hB hab
  dsimp only at hab
  by_cases h1 : shiftSet i j A ∉ 𝒜 <;> by_cases h2 : shiftSet i j B ∉ 𝒜
  · rw [if_pos h1, if_pos h2] at hab
    have hA' := shiftSet_mem_of_ne (fun heq => h1 (heq ▸ hA))
    have hB' := shiftSet_mem_of_ne (fun heq => h2 (heq ▸ hB))
    rw [hA'.2.2, hB'.2.2] at hab
    have hrec := congrArg (fun S => insert j (S.erase i)) hab
    rwa [shiftSet_involutive_recover hA'.1 hA'.2.1 hij,
      shiftSet_involutive_recover hB'.1 hB'.2.1 hij] at hrec
  · rw [if_pos h1, if_neg h2] at hab
    exact (h1 (hab ▸ hB)).elim
  · rw [if_neg h1, if_pos h2] at hab
    exact (h2 (hab.symm ▸ hA)).elim
  · rw [if_neg h1, if_neg h2] at hab
    exact hab

lemma uniform_shiftFamily {k : ℕ} (i j : ℕ) {𝒜 : Finset (Finset ℕ)} (hU : IsUniform k 𝒜) :
    IsUniform k (shiftFamily i j 𝒜) := by
  intro B hB
  rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
  by_cases h1 : shiftSet i j A ∉ 𝒜
  · rw [if_pos h1, card_shiftSet, hU A hA]
  · rw [if_neg h1]; exact hU A hA

lemma mem_shiftFamily_iff {i j : ℕ} (hij : i ≠ j) {𝒜 : Finset (Finset ℕ)} {B : Finset ℕ} :
    B ∈ shiftFamily i j 𝒜 ↔
      (B ∈ 𝒜 ∧ (j ∈ B → i ∉ B → insert i (B.erase j) ∈ 𝒜)) ∨
      (B ∉ 𝒜 ∧ i ∈ B ∧ j ∉ B ∧ insert j (B.erase i) ∈ 𝒜) := by
  constructor
  · intro hB
    rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
    by_cases hs : shiftSet i j A ∉ 𝒜
    · rw [if_pos hs]
      have hA' := shiftSet_mem_of_ne (fun heq => hs (heq ▸ hA))
      right
      rw [hA'.2.2]
      refine ⟨hA'.2.2 ▸ hs, Finset.mem_insert_self i _, ?_, ?_⟩
      · simp [hij.symm]
      · rwa [shiftSet_involutive_recover hA'.1 hA'.2.1 hij]
    · rw [if_neg hs]
      push Not at hs
      left
      refine ⟨hA, fun hj hi => ?_⟩
      simpa [shiftSet, hj, hi] using hs
  · rintro (⟨hBA, hclosed⟩ | ⟨hBnot, hiB, hjB, hpre⟩)
    · refine Finset.mem_image.mpr ⟨B, hBA, ?_⟩
      have hs : shiftSet i j B ∈ 𝒜 := by
        unfold shiftSet
        split_ifs with hc
        · exact hclosed hc.1 hc.2
        · exact hBA
      simp [hs]
    · let A := insert j (B.erase i)
      have hjA : j ∈ A := Finset.mem_insert_self j _
      have hiA : i ∉ A := by simp [A, hij]
      have hsh : shiftSet i j A = B := by
        unfold shiftSet
        rw [if_pos ⟨hjA, hiA⟩]
        have hj_not : j ∉ B.erase i := fun h => hjB (Finset.mem_of_mem_erase h)
        rw [Finset.erase_insert hj_not, Finset.insert_erase hiB]
      refine Finset.mem_image.mpr ⟨A, hpre, ?_⟩
      rw [hsh, if_pos hBnot]

/-- **Shadow Compression Theorem**: Shifting `(i, j)` weakly shrinks the lower shadow:
    `∂(S_{i, j}(𝒜)) ⊆ S_{i, j}(∂𝒜)`. -/
theorem shadow_shift_subset (i j : ℕ) (hij : i ≠ j) (𝒜 : Finset (Finset ℕ)) :
    shadow (shiftFamily i j 𝒜) ⊆ shiftFamily i j (shadow 𝒜) := by
  intro B hB
  rcases mem_shadow_iff.mp hB with ⟨A, hA, x, hxA, rfl⟩
  rw [mem_shiftFamily_iff hij] at hA ⊢
  rcases hA with ⟨hA_mem, hA_closed⟩ | ⟨hA_not, hiA, hjA, hA_pre⟩
  · -- Case 1: `A ∈ 𝒜` and if `j ∈ A ∧ i ∉ A` then `insert i (A.erase j) ∈ 𝒜`!
    left
    refine ⟨mem_shadow_iff.mpr ⟨A, hA_mem, x, hxA, rfl⟩, fun hjB hiB => ?_⟩
    have hjA : j ∈ A := Finset.mem_of_mem_erase hjB
    have hxj : x ≠ j := fun h => Finset.notMem_erase x A (h ▸ hjB)
    by_cases hiA : i ∈ A
    · -- Since `i ∉ A.erase x` and `i ∈ A`, we must have `x = i`!
      have hxi : x = i := by
        by_contra hne
        exact hiB (Finset.mem_erase.mpr ⟨Ne.symm hne, hiA⟩)
      subst x
      have heq : insert i ((A.erase i).erase j) = A.erase j := by
        ext y
        simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases hyi : y = i
        · subst hyi; simp [hij, hiA]
        · simp [hyi]
      rw [heq]
      exact mem_shadow_iff.mpr ⟨A, hA_mem, j, hjA, rfl⟩
    · -- `j ∈ A` and `i ∉ A`, so `A' = insert i (A.erase j) ∈ 𝒜`!
      have hA' : insert i (A.erase j) ∈ 𝒜 := hA_closed hjA hiA
      have hxi : x ≠ i := fun h => hiA (h ▸ hxA)
      have hxA' : x ∈ insert i (A.erase j) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hxA⟩)
      have heq : ((insert i (A.erase j)).erase x) = insert i ((A.erase x).erase j) := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_insert]
        by_cases hyi : y = i
        · subst hyi; simp [hxi.symm]
        · simp only [hyi, false_or, or_false]; tauto
      exact mem_shadow_iff.mpr ⟨insert i (A.erase j), hA', x, hxA', heq⟩
  · -- Case 2: `A ∉ 𝒜`, `i ∈ A`, `j ∉ A`, and `A₀ = insert j (A.erase i) ∈ 𝒜`!
    let A₀ := insert j (A.erase i)
    by_cases hxi : x = i
    · subst x
      -- `A.erase i = A₀.erase j ∈ shadow 𝒜`, and `j ∉ A.erase i`!
      have hj_not : j ∉ A.erase i := fun h => hjA (Finset.mem_of_mem_erase h)
      have hmem : A.erase i ∈ shadow 𝒜 :=
        mem_shadow_iff.mpr ⟨A₀, hA_pre, j, Finset.mem_insert_self j _, Finset.erase_insert hj_not⟩
      left
      exact ⟨hmem, fun hjB => (hj_not hjB).elim⟩
    · -- `x ≠ i`, and since `j ∉ A` we have `x ≠ j`, so `x ∈ A₀`!
      have hxj : x ≠ j := fun h => hjA (h ▸ hxA)
      have hxA₀ : x ∈ A₀ := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi, hxA⟩)
      have hpre_eq : insert j ((A.erase x).erase i) = A₀.erase x := by
        ext y
        simp only [A₀, Finset.mem_insert, Finset.mem_erase]
        by_cases hyj : y = j
        · subst hyj; simp [hxj.symm]
        · simp only [hyj, false_or, or_false]; tauto
      have hB_pre : insert j ((A.erase x).erase i) ∈ shadow 𝒜 :=
        mem_shadow_iff.mpr ⟨A₀, hA_pre, x, hxA₀, hpre_eq.symm⟩
      have hiB : i ∈ A.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxi, hiA⟩
      have hjB : j ∉ A.erase x := fun h => hjA (Finset.mem_of_mem_erase h)
      by_cases hB_in : A.erase x ∈ shadow 𝒜
      · left; exact ⟨hB_in, fun hj => (hjB hj).elim⟩
      · right; exact ⟨hB_in, hiB, hjB, hB_pre⟩

lemma card_shadow_shiftFamily_le (i j : ℕ) (hij : i ≠ j) (𝒜 : Finset (Finset ℕ)) :
    (shadow (shiftFamily i j 𝒜)).card ≤ (shadow 𝒜).card :=
  le_trans (Finset.card_le_card (shadow_shift_subset i j hij 𝒜))
    (le_of_eq (card_shiftFamily i j hij (shadow 𝒜)))

/-- Total element-sum weight of a family, strictly decreasing on every nontrivial `(i, j)`-shift (`i < j`). -/
def familyWeight (𝒜 : Finset (Finset ℕ)) : ℕ :=
  ∑ A ∈ 𝒜, ∑ x ∈ A, x

lemma weight_shiftSet_lt {i j : ℕ} (hij : i < j) {A : Finset ℕ} (hj : j ∈ A) (hi : i ∉ A) :
    (∑ x ∈ insert i (A.erase j), x) < ∑ x ∈ A, x := by
  have hi_not : i ∉ A.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hi_not]
  have hsplit := Finset.add_sum_erase A (fun x => x) hj
  omega

/-- Every `k`-uniform family compresses to a left-shifted `k`-uniform family with equal size
    and no larger lower shadow. -/
theorem exists_leftShifted_compression {k : ℕ} (𝒜 : Finset (Finset ℕ)) (hU : IsUniform k 𝒜) :
    ∃ ℬ : Finset (Finset ℕ),
      IsUniform k ℬ ∧ IsLeftShifted ℬ ∧ ℬ.card = 𝒜.card ∧ (shadow ℬ).card ≤ (shadow 𝒜).card := by
  -- Strong induction on `w = familyWeight 𝒜`!
  suffices h : ∀ w : ℕ, ∀ 𝒜 : Finset (Finset ℕ), familyWeight 𝒜 = w → IsUniform k 𝒜 →
      ∃ ℬ : Finset (Finset ℕ),
        IsUniform k ℬ ∧ IsLeftShifted ℬ ∧ ℬ.card = 𝒜.card ∧ (shadow ℬ).card ≤ (shadow 𝒜).card from
    h (familyWeight 𝒜) 𝒜 rfl hU
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro 𝒜 hw hU𝒜
    by_cases hls : IsLeftShifted 𝒜
    · exact ⟨𝒜, hU𝒜, hls, rfl, le_rfl⟩
    · unfold IsLeftShifted at hls
      push Not at hls
      obtain ⟨i, j, hij, A₀, hA₀, hj₀, hi₀, hnot₀⟩ := hls
      let 𝒜' := shiftFamily i j 𝒜
      have hne : i ≠ j := ne_of_lt hij
      have hw_lt : familyWeight 𝒜' < w := by
        rw [← hw]
        unfold familyWeight 𝒜' shiftFamily
        rw [Finset.sum_image (by
          intro A hA B hB hab
          dsimp only at hab
          by_cases h1 : shiftSet i j A ∉ 𝒜 <;> by_cases h2 : shiftSet i j B ∉ 𝒜
          · rw [if_pos h1, if_pos h2] at hab
            have hA' := shiftSet_mem_of_ne (fun heq => h1 (heq ▸ hA))
            have hB' := shiftSet_mem_of_ne (fun heq => h2 (heq ▸ hB))
            rw [hA'.2.2, hB'.2.2] at hab
            have hrec := congrArg (fun S => insert j (S.erase i)) hab
            rwa [shiftSet_involutive_recover hA'.1 hA'.2.1 hne,
              shiftSet_involutive_recover hB'.1 hB'.2.1 hne] at hrec
          · rw [if_pos h1, if_neg h2] at hab; exact (h1 (hab ▸ hB)).elim
          · rw [if_neg h1, if_pos h2] at hab; exact (h2 (hab.symm ▸ hA)).elim
          · rw [if_neg h1, if_neg h2] at hab; exact hab)]
        refine Finset.sum_lt_sum (fun A hA => ?_) ⟨A₀, hA₀, ?_⟩
        · by_cases hs : shiftSet i j A ∉ 𝒜
          · rw [if_pos hs]
            have hA' := shiftSet_mem_of_ne (fun heq => hs (heq ▸ hA))
            rw [hA'.2.2]
            exact le_of_lt (weight_shiftSet_lt hij hA'.1 hA'.2.1)
          · rw [if_neg hs]
        · have hsh₀ : shiftSet i j A₀ = insert i (A₀.erase j) := if_pos ⟨hj₀, hi₀⟩
          rw [if_pos (by rwa [hsh₀]), hsh₀]
          exact weight_shiftSet_lt hij hj₀ hi₀
      obtain ⟨ℬ, hUℬ, hlsℬ, hcardℬ, hshℬ⟩ := ih (familyWeight 𝒜') hw_lt 𝒜' rfl (uniform_shiftFamily i j hU𝒜)
      exact ⟨ℬ, hUℬ, hlsℬ, hcardℬ.trans (card_shiftFamily i j hne 𝒜),
        le_trans hshℬ (card_shadow_shiftFamily_le i j hne 𝒜)⟩

/-! ## Section 2: Left-Shifted Split Lemma (Frankl 1984) -/

/-- For a left-shifted `(k + 1)`-uniform family `ℬ`, splitting by membership of `0` yields
    `ℬ₀` (`k`-uniform) and `ℬ₁` (`(k + 1)`-uniform) with:
    `|ℬ| = |ℬ₀| + |ℬ₁|`, `shadow ℬ₁ ⊆ ℬ₀`, and `|ℬ₀| + |shadow ℬ₀| ≤ |shadow ℬ|`. -/
theorem leftShifted_split {k : ℕ} {ℬ : Finset (Finset ℕ)}
    (hU : IsUniform (k + 1) ℬ) (hls : IsLeftShifted ℬ) :
    ∃ ℬ₀ ℬ₁ : Finset (Finset ℕ),
      IsUniform k ℬ₀ ∧ IsUniform (k + 1) ℬ₁ ∧
      ℬ.card = ℬ₀.card + ℬ₁.card ∧
      shadow ℬ₁ ⊆ ℬ₀ ∧
      ℬ₀.card + (shadow ℬ₀).card ≤ (shadow ℬ).card := by
  let ℬwith0 := ℬ.filter (fun A => 0 ∈ A)
  let ℬ₁ := ℬ.filter (fun A => 0 ∉ A)
  let ℬ₀ := ℬwith0.image (fun A => A.erase 0)
  have hcard_ℬ₀ : ℬ₀.card = ℬwith0.card := by
    apply Finset.card_image_of_injOn
    intro A hA B hB hab
    have h0A : 0 ∈ A := (Finset.mem_filter.mp hA).2
    have h0B : 0 ∈ B := (Finset.mem_filter.mp hB).2
    have hrec := congrArg (fun S => insert 0 S) hab
    rwa [Finset.insert_erase h0A, Finset.insert_erase h0B] at hrec
  have hcard_split : ℬ.card = ℬ₀.card + ℬ₁.card := by
    rw [hcard_ℬ₀]
    exact (Finset.card_filter_add_card_filter_not (s := ℬ) (p := fun A => 0 ∈ A)).symm
  have hU₀ : IsUniform k ℬ₀ := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
    have hA' := Finset.mem_filter.mp hA
    rw [Finset.card_erase_of_mem hA'.2, hU A hA'.1]; omega
  have hU₁ : IsUniform (k + 1) ℬ₁ := fun A hA => hU A (Finset.mem_filter.mp hA).1
  have hsub : shadow ℬ₁ ⊆ ℬ₀ := by
    intro B hB
    rcases mem_shadow_iff.mp hB with ⟨A, hA₁, j, hjA, rfl⟩
    have hA' := Finset.mem_filter.mp hA₁
    have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hj0 => hA'.2 (hj0 ▸ hjA)
    have hins : insert 0 (A.erase j) ∈ ℬ := hls 0 j hj_pos A hA'.1 hjA hA'.2
    have h0not : 0 ∉ A.erase j := fun h => hA'.2 (Finset.mem_of_mem_erase h)
    refine Finset.mem_image.mpr ⟨insert 0 (A.erase j),
      Finset.mem_filter.mpr ⟨hins, Finset.mem_insert_self 0 _⟩,
      Finset.erase_insert h0not⟩
  -- `shadow ℬ` contains the DISJOINT sets `ℬ₀` (all missing `0`) and `(shadow ℬ₀).image (insert 0)` (all containing `0`)!
  let S_no0 := ℬ₀
  let S_yes0 := (shadow ℬ₀).image (fun C => insert 0 C)
  have hno0_sub : S_no0 ⊆ shadow ℬ := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
    have hA' := Finset.mem_filter.mp hA
    exact mem_shadow_iff.mpr ⟨A, hA'.1, 0, hA'.2, rfl⟩
  have hyes0_sub : S_yes0 ⊆ shadow ℬ := by
    intro D hD
    rcases Finset.mem_image.mp hD with ⟨C, hC, rfl⟩
    rcases mem_shadow_iff.mp hC with ⟨B, hB₀, y, hyB, rfl⟩
    rcases Finset.mem_image.mp hB₀ with ⟨A, hA, rfl⟩
    have hA' := Finset.mem_filter.mp hA
    have hyA : y ∈ A := Finset.mem_of_mem_erase hyB
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hyB).1
    have heq : A.erase y = insert 0 ((A.erase 0).erase y) := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_erase]
      by_cases hz0 : z = 0
      · subst hz0; simp [hy0.symm, hA'.2]
      · simp only [hz0, false_or]; tauto
    exact mem_shadow_iff.mpr ⟨A, hA'.1, y, hyA, heq⟩
  have hdisj : Disjoint S_no0 S_yes0 := by
    rw [Finset.disjoint_left]
    intro B hB1 hB2
    rcases Finset.mem_image.mp hB1 with ⟨A, _, rfl⟩
    rcases Finset.mem_image.mp hB2 with ⟨C, _, hC⟩
    have h0in : 0 ∈ A.erase 0 := hC ▸ Finset.mem_insert_self 0 C
    exact Finset.notMem_erase 0 A h0in
  have hcard_yes0 : S_yes0.card = (shadow ℬ₀).card := by
    apply Finset.card_image_of_injOn
    intro C₁ hC₁ C₂ hC₂ hEq
    have h0not : ∀ C ∈ shadow ℬ₀, 0 ∉ C := fun C hC => by
      rcases mem_shadow_iff.mp hC with ⟨B, hB₀, y, _, rfl⟩
      rcases Finset.mem_image.mp hB₀ with ⟨A, _, rfl⟩
      intro h0; exact Finset.notMem_erase 0 A (Finset.mem_of_mem_erase h0)
    have hrec := congrArg (fun S => S.erase 0) hEq
    rwa [Finset.erase_insert (h0not C₁ hC₁), Finset.erase_insert (h0not C₂ hC₂)] at hrec
  have hsh_ge : ℬ₀.card + (shadow ℬ₀).card ≤ (shadow ℬ).card := by
    rw [← hcard_yes0, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hno0_sub hyes0_sub)
  exact ⟨ℬ₀, ℬ₁, hU₀, hU₁, hcard_split, hsub, hsh_ge⟩

/-! ## Section 3: Exact Cascade Shadow Function & Colex Initial Segments -/

private lemma choose_succ (n k : ℕ) :
    Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
  Nat.choose_succ_succ n k

private lemma cascadeTop_exists (k m : ℕ) :
    ∃ a : ℕ, k = 0 ∨ m < Nat.choose (a + 1) k := by
  by_cases hk : k = 0
  · exact ⟨0, Or.inl hk⟩
  · refine ⟨m + k, Or.inr ?_⟩
    have h1 : m + 2 ≤ Nat.choose (m + k + 1) k := by
      rw [← Nat.choose_symm (by omega : k ≤ m + k + 1), show m + k + 1 - k = m + 1 by omega]
      have hge : Nat.choose (m + 2) (m + 1) ≤ Nat.choose (m + k + 1) (m + 1) :=
        Nat.choose_le_choose (m + 1) (by omega)
      have hbase : Nat.choose (m + 2) (m + 1) = m + 2 := by
        rw [← Nat.choose_symm (by omega : m + 1 ≤ m + 2), show m + 2 - (m + 1) = 1 by omega,
          Nat.choose_one_right]
      omega
    omega

/-- Exact top cascade index `a ≥ k` such that `Nat.choose a k ≤ m < Nat.choose (a + 1) k` (for `k ≥ 1`, `m ≥ 1`). -/
noncomputable def cascadeTop (k m : ℕ) : ℕ :=
  Nat.find (cascadeTop_exists k m)

lemma cascadeTop_spec {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    k ≤ cascadeTop k m ∧
    Nat.choose (cascadeTop k m) k ≤ m ∧
    m < Nat.choose (cascadeTop k m + 1) k := by
  have hspec : k = 0 ∨ m < Nat.choose (cascadeTop k m + 1) k :=
    Nat.find_spec (cascadeTop_exists k m)
  have hlt : m < Nat.choose (cascadeTop k m + 1) k := hspec.resolve_left (by omega)
  have hmin : ∀ a < cascadeTop k m, ¬ (k = 0 ∨ m < Nat.choose (a + 1) k) :=
    fun a ha => Nat.find_min (cascadeTop_exists k m) ha
  have hpos : 0 < cascadeTop k m := by
    by_contra h0
    have ha0 : cascadeTop k m = 0 := Nat.eq_zero_of_not_pos h0
    rw [ha0] at hlt
    cases k with
    | zero => omega
    | succ r =>
      cases r with
      | zero => simp at hlt; omega
      | succ s =>
        have : Nat.choose 1 (s + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [this] at hlt; omega
  have hle : Nat.choose (cascadeTop k m) k ≤ m := by
    have h1 := hmin (cascadeTop k m - 1) (by omega)
    rw [show cascadeTop k m - 1 + 1 = cascadeTop k m by omega] at h1
    omega
  have hk_le : k ≤ cascadeTop k m := by
    by_contra hlt_k; push Not at hlt_k
    have h0 : Nat.choose (cascadeTop k m + 1) k ≤ 1 := by
      rcases lt_or_eq_of_le (show cascadeTop k m + 1 ≤ k by omega) with hlt1 | heq1
      · rw [Nat.choose_eq_zero_of_lt hlt1]; omega
      · rw [heq1, Nat.choose_self]
    omega
  exact ⟨hk_le, hle, hlt⟩

lemma cascadeTop_unique {k m a : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (h1 : Nat.choose a k ≤ m) (h2 : m < Nat.choose (a + 1) k) :
    cascadeTop k m = a := by
  obtain ⟨_, hle, hlt⟩ := cascadeTop_spec hk hm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt' | hgt'
  · have hmono : Nat.choose (cascadeTop k m + 1) k ≤ Nat.choose a k :=
      Nat.choose_le_choose k (by omega)
    omega
  · have hmono : Nat.choose (a + 1) k ≤ Nat.choose (cascadeTop k m) k :=
      Nat.choose_le_choose k (by omega)
    omega

/-- Exact Kruskal–Katona `k`-cascade lower-shadow function `∂_k(m)`. -/
noncomputable def cascadeShadow : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, m => if m = 0 then 0 else 1
  | k + 2, m =>
    if m = 0 then 0
    else
      let a := cascadeTop (k + 2) m
      Nat.choose a (k + 1) + cascadeShadow (k + 1) (m - Nat.choose a (k + 2))

lemma cascadeShadow_zero (k : ℕ) : cascadeShadow k 0 = 0 := by
  cases k with
  | zero => rfl
  | succ r => cases r <;> simp [cascadeShadow]

lemma cascadeShadow_eq_of_bounds {k m a : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (h1 : Nat.choose a (k + 1) ≤ m) (h2 : m < Nat.choose (a + 1) (k + 1)) :
    cascadeShadow (k + 1) m = Nat.choose a k + cascadeShadow k (m - Nat.choose a (k + 1)) := by
  cases k with
  | zero => omega
  | succ r =>
    have hm0 : m ≠ 0 := by omega
    have ha : cascadeTop (r + 2) m = a := cascadeTop_unique (by omega) hm h1 h2
    simp [cascadeShadow, hm0, ha]

lemma cascadeShadow_choose (k a : ℕ) (hk : 1 ≤ k) (ha : k ≤ a) :
    cascadeShadow k (Nat.choose a k) = Nat.choose a (k - 1) := by
  cases k with
  | zero => omega
  | succ r =>
    cases r with
    | zero =>
      simp [cascadeShadow, Nat.choose_zero_right]
      omega
    | succ s =>
      have hpos : 1 ≤ Nat.choose a (s + 2) := Nat.choose_pos ha
      have hlt : Nat.choose a (s + 2) < Nat.choose (a + 1) (s + 2) := by
        have hpas : Nat.choose (a + 1) (s + 2) = Nat.choose a (s + 1) + Nat.choose a (s + 2) :=
          choose_succ a (s + 1)
        have : 0 < Nat.choose a (s + 1) := Nat.choose_pos (by omega)
        omega
      rw [cascadeShadow_eq_of_bounds (by omega) hpos le_rfl hlt, Nat.sub_self, cascadeShadow_zero, add_zero]
      rfl

/-- Upper bound & monotonicity of `cascadeShadow`:
    (1) if `m < choose a k`, then `cascadeShadow k m ≤ choose a (k - 1)`;
    (2) `cascadeShadow k` is monotone in `m`. -/
theorem cascadeShadow_lt_choose_and_mono :
    ∀ k : ℕ, 1 ≤ k →
      (∀ a m : ℕ, m < Nat.choose a k → cascadeShadow k m ≤ Nat.choose a (k - 1)) ∧
      (∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → cascadeShadow k m₁ ≤ cascadeShadow k m₂) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ r ih =>
    intro _
    cases r with
    | zero =>
      refine ⟨fun a m hm => ?_, fun m₁ m₂ h12 => ?_⟩
      · simp [cascadeShadow]; split_ifs <;> simp
      · simp [cascadeShadow]; split_ifs <;> omega
    | succ s =>
      change (∀ a m : ℕ, m < Nat.choose a (s + 2) → cascadeShadow (s + 2) m ≤ Nat.choose a (s + 1)) ∧
        (∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → cascadeShadow (s + 2) m₁ ≤ cascadeShadow (s + 2) m₂)
      obtain ⟨ih_lt, ih_mono⟩ := ih (by omega)
      have hlt_bound : ∀ a m : ℕ, m < Nat.choose a (s + 2) → cascadeShadow (s + 2) m ≤ Nat.choose a (s + 1) := by
        intro a m hm
        by_cases hm0 : m = 0
        · subst hm0; simp [cascadeShadow]
        · obtain ⟨ha_ge, hle, hlt⟩ := cascadeTop_spec (k := s + 2) (m := m) (by omega) (by omega)
          set a' := cascadeTop (s + 2) m
          have ha'_lt : a' < a := by
            by_contra hge; push Not at hge
            have hmono := Nat.choose_le_choose (s + 2) hge
            omega
          have hrem_lt : m - Nat.choose a' (s + 2) < Nat.choose a' (s + 1) := by
            have hpas : Nat.choose (a' + 1) (s + 2) = Nat.choose a' (s + 1) + Nat.choose a' (s + 2) :=
              choose_succ a' (s + 1)
            omega
          have hih := ih_lt a' (m - Nat.choose a' (s + 2)) hrem_lt
          simp only [Nat.add_sub_cancel] at hih
          have heq : cascadeShadow (s + 2) m =
              Nat.choose a' (s + 1) + cascadeShadow (s + 1) (m - Nat.choose a' (s + 2)) :=
            cascadeShadow_eq_of_bounds (by omega) (by omega) hle hlt
          rw [heq]
          have hsum : Nat.choose a' (s + 1) + Nat.choose a' s = Nat.choose (a' + 1) (s + 1) := by
            rw [choose_succ]; omega
          have hmono_a : Nat.choose (a' + 1) (s + 1) ≤ Nat.choose a (s + 1) :=
            Nat.choose_le_choose (s + 1) (by omega)
          omega
      refine ⟨hlt_bound, fun m₁ m₂ h12 => ?_⟩
      by_cases hm1 : m₁ = 0
      · subst hm1; simp [cascadeShadow]
      · have hm2 : 1 ≤ m₂ := by omega
        obtain ⟨ha1_ge, hle1, hlt1⟩ := cascadeTop_spec (k := s + 2) (m := m₁) (by omega) (by omega)
        obtain ⟨ha2_ge, hle2, hlt2⟩ := cascadeTop_spec (k := s + 2) (m := m₂) (by omega) hm2
        set a₁ := cascadeTop (s + 2) m₁
        set a₂ := cascadeTop (s + 2) m₂
        have ha12 : a₁ ≤ a₂ := by
          by_contra hgt; push Not at hgt
          have := Nat.choose_le_choose (s + 2) (show a₂ + 1 ≤ a₁ by omega)
          omega
        rcases eq_or_lt_of_le ha12 with heq_a | hlt_a
        · rw [cascadeShadow_eq_of_bounds (by omega) (by omega) hle1 hlt1,
              cascadeShadow_eq_of_bounds (by omega) hm2 hle2 hlt2, heq_a]
          exact Nat.add_le_add_left (ih_mono (m₁ - Nat.choose a₂ (s + 2)) (m₂ - Nat.choose a₂ (s + 2)) (by omega)) _
        · have h1 := hlt_bound a₂ m₁ (lt_of_lt_of_le hlt1 (Nat.choose_le_choose (s + 2) (by omega)))
          rw [cascadeShadow_eq_of_bounds (by omega) hm2 hle2 hlt2]
          omega

lemma cascadeShadow_mono {k m₁ m₂ : ℕ} (hk : 1 ≤ k) (h : m₁ ≤ m₂) :
    cascadeShadow k m₁ ≤ cascadeShadow k m₂ :=
  (cascadeShadow_lt_choose_and_mono k hk).2 m₁ m₂ h

/-- **Frankl–Katona Exact Cascade Split Inequality (proved 100% from scratch)**:
    For every `k ≥ 2` and all `m₀, m₁ : ℕ`:
    if `cascadeShadow k m₁ ≤ m₀`, then `cascadeShadow k (m₀ + m₁) ≤ m₀ + cascadeShadow (k - 1) m₀`. -/
theorem cascadeShadow_split_le :
    ∀ k : ℕ, 2 ≤ k → ∀ m₀ m₁ : ℕ,
      cascadeShadow k m₁ ≤ m₀ →
      cascadeShadow k (m₀ + m₁) ≤ m₀ + cascadeShadow (k - 1) m₀ := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ r ih =>
    intro hk m₀ m₁ hcond
    by_cases hm : m₀ + m₁ = 0
    · rw [hm, cascadeShadow_zero]; omega
    obtain ⟨ha_ge, hle_m, hlt_m⟩ := cascadeTop_spec (k := r + 1) (m := m₀ + m₁) (by omega) (by omega)
    set a := cascadeTop (r + 1) (m₀ + m₁)
    have hsplit_m : cascadeShadow (r + 1) (m₀ + m₁) =
        Nat.choose a r + cascadeShadow r (m₀ + m₁ - Nat.choose a (r + 1)) :=
      cascadeShadow_eq_of_bounds (by omega) (by omega) hle_m hlt_m
    -- Step 1: Rule out `m₀ < choose (a - 1) r`!
    have hm0_ge : Nat.choose (a - 1) r ≤ m₀ := by
      by_contra hlt0; push Not at hlt0
      have hpas : Nat.choose a (r + 1) = Nat.choose (a - 1) (r + 1) + Nat.choose (a - 1) r := by
        have h1 : a = (a - 1) + 1 := by omega
        conv_lhs => rw [h1, choose_succ]
        omega
      by_cases ha_eq : a = r + 1
      · have h1 : Nat.choose (a - 1) r = 1 := by rw [ha_eq, Nat.add_sub_cancel, Nat.choose_self]
        have hm0_zero : m₀ = 0 := by omega
        have hch_a : Nat.choose a (r + 1) = 1 := by rw [ha_eq, Nat.choose_self]
        have hm1_pos : 1 ≤ m₁ := by omega
        have hsh1 : Nat.choose (r + 1) r ≤ cascadeShadow (r + 1) m₁ := by
          have := cascadeShadow_mono (k := r + 1) (by omega) hm1_pos
          have hch1 : cascadeShadow (r + 1) (Nat.choose (r + 1) (r + 1)) = Nat.choose (r + 1) r :=
            cascadeShadow_choose (r + 1) (r + 1) (by omega) le_rfl
          rw [Nat.choose_self] at hch1
          omega
        have hpos_ch : 1 ≤ Nat.choose (r + 1) r := Nat.choose_pos (by omega)
        omega
      · have hm1_ge : Nat.choose (a - 1) (r + 1) ≤ m₁ := by omega
        have hsh1 : Nat.choose (a - 1) r ≤ cascadeShadow (r + 1) m₁ := by
          have h1 := cascadeShadow_mono (k := r + 1) (by omega) hm1_ge
          have h2 := cascadeShadow_choose (r + 1) (a - 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at h2
          omega
        omega
    -- Step 2: Case split on `choose a r ≤ m₀` vs `m₀ < choose a r`!
    by_cases hbig : Nat.choose a r ≤ m₀
    · rw [hsplit_m]
      simp only [Nat.add_sub_cancel]
      have hrem_lt : m₀ + m₁ - Nat.choose a (r + 1) < Nat.choose a r := by
        rw [choose_succ] at hlt_m; omega
      have hmono := cascadeShadow_mono (k := r) (by omega) (le_trans (le_of_lt hrem_lt) hbig)
      omega
    · push Not at hbig
      -- Here `choose (a - 1) r ≤ m₀ < choose a r`!
      have hpas_m : Nat.choose a (r + 1) = Nat.choose (a - 1) (r + 1) + Nat.choose (a - 1) r := by
        have h1 : a = (a - 1) + 1 := by omega
        conv_lhs => rw [h1, choose_succ]
        omega
      cases r with
      | zero => omega
      | succ s =>
        cases s with
        | zero =>
          -- `k = 2`: `choose (a - 1) 1 ≤ m₀ < choose a 1`, so `m₀ = a - 1 ≥ 1`!
          change Nat.choose (a - 1) 1 ≤ m₀ at hm0_ge
          change m₀ < Nat.choose a 1 at hbig
          change cascadeShadow 2 m₁ ≤ m₀ at hcond
          have hm0_eq : m₀ = a - 1 := by simp only [Nat.choose_one_right] at hm0_ge hbig; omega
          have hm1_le : m₁ ≤ Nat.choose (a - 1) 2 := by
            by_contra hgt1; push Not at hgt1
            by_cases ha2 : a = 2
            · have hm0_1 : m₀ = 1 := by omega
              have hch0 : Nat.choose (a - 1) 2 = 0 := by rw [ha2]; rfl
              have h1 := cascadeShadow_mono (k := 2) (by omega) (show 1 ≤ m₁ by omega)
              have h2 := cascadeShadow_choose 2 2 (by omega) le_rfl
              rw [Nat.choose_self] at h2
              simp only [Nat.reduceSub, Nat.choose_one_right] at h2
              omega
            · have hm1_pos : 1 ≤ m₁ := by omega
              have hlt_a : m₁ < Nat.choose a 2 := by
                by_contra hge_a; push Not at hge_a
                have h1 := cascadeShadow_mono (k := 2) (by omega) hge_a
                have h2 := cascadeShadow_choose 2 a (by omega) (by omega)
                simp only [Nat.reduceSub, Nat.choose_one_right] at h2
                omega
              have heq1 := cascadeShadow_eq_of_bounds (k := 1) (m := m₁) (a := a - 1)
                (by omega) hm1_pos (by exact Nat.le_of_lt hgt1) (by rwa [show a - 1 + 1 = a by omega])
              change cascadeShadow 2 m₁ = Nat.choose (a - 1) 1 + cascadeShadow 1 (m₁ - Nat.choose (a - 1) 2) at heq1
              have hrem1 : cascadeShadow 1 (m₁ - Nat.choose (a - 1) 2) = 1 := by
                simp [cascadeShadow, show m₁ - Nat.choose (a - 1) 2 ≠ 0 by omega]
              simp only [Nat.choose_one_right] at heq1
              omega
          have hrem0 : m₀ + m₁ - Nat.choose a 2 = 0 := by
            change Nat.choose a 2 = Nat.choose (a - 1) 2 + Nat.choose (a - 1) 1 at hpas_m
            simp only [Nat.choose_one_right] at hpas_m
            omega
          change cascadeShadow 2 (m₀ + m₁) ≤ m₀ + cascadeShadow 1 m₀
          change cascadeShadow 2 (m₀ + m₁) = Nat.choose a 1 + cascadeShadow 1 (m₀ + m₁ - Nat.choose a 2) at hsplit_m
          rw [hsplit_m, hrem0, cascadeShadow_zero, add_zero, Nat.choose_one_right]
          have hm0_pos : m₀ ≠ 0 := by omega
          simp [cascadeShadow, hm0_pos]; omega
        | succ t =>
          -- `k = t + 3 ≥ 3`: `choose (a - 1) (t + 2) ≤ m₀ < choose a (t + 2)`!
          change cascadeShadow (t + 3) (m₀ + m₁) ≤ m₀ + cascadeShadow (t + 2) m₀
          change cascadeShadow (t + 3) (m₀ + m₁) =
            Nat.choose a (t + 2) + cascadeShadow (t + 2) (m₀ + m₁ - Nat.choose a (t + 3)) at hsplit_m
          change Nat.choose (a - 1) (t + 2) ≤ m₀ at hm0_ge
          change m₀ < Nat.choose a (t + 2) at hbig
          change Nat.choose a (t + 3) = Nat.choose (a - 1) (t + 3) + Nat.choose (a - 1) (t + 2) at hpas_m
          change cascadeShadow (t + 3) m₁ ≤ m₀ at hcond
          set d := m₀ - Nat.choose (a - 1) (t + 2)
          have hm0_pos : 1 ≤ m₀ := by
            have := Nat.choose_pos (show t + 2 ≤ a - 1 by omega); omega
          have hm0_sh : cascadeShadow (t + 2) m₀ =
              Nat.choose (a - 1) (t + 1) + cascadeShadow (t + 1) d :=
            cascadeShadow_eq_of_bounds (k := t + 1) (m := m₀) (a := a - 1)
              (by omega) hm0_pos hm0_ge (by rwa [show a - 1 + 1 = a by omega])
          have hpas_top : Nat.choose a (t + 2) = Nat.choose (a - 1) (t + 2) + Nat.choose (a - 1) (t + 1) := by
            have h1 : a = (a - 1) + 1 := by omega
            have h2 : Nat.choose ((a - 1) + 1) (t + 2) = Nat.choose (a - 1) (t + 1) + Nat.choose (a - 1) (t + 2) :=
              choose_succ (a - 1) (t + 1)
            rw [← h1] at h2
            omega
          rw [hsplit_m, hm0_sh]
          suffices hsuff : cascadeShadow (t + 2) (m₀ + m₁ - Nat.choose a (t + 3)) ≤ d + cascadeShadow (t + 1) d by
            omega
          by_cases hm1_le : m₁ ≤ Nat.choose (a - 1) (t + 3)
          · have hrem_le : m₀ + m₁ - Nat.choose a (t + 3) ≤ d := by omega
            have h1 := cascadeShadow_mono (k := t + 2) (by omega) hrem_le
            have h2 := ih (by omega) d 0 (by rw [cascadeShadow_zero]; omega)
            change cascadeShadow (t + 2) (d + 0) ≤ d + cascadeShadow (t + 1) d at h2
            rw [add_zero] at h2
            omega
          · push Not at hm1_le
            have hm1_lt : m₁ < Nat.choose a (t + 3) := by
              by_contra hge; push Not at hge
              have h1 := cascadeShadow_mono (k := t + 3) (by omega) hge
              have h2 := cascadeShadow_choose (t + 3) a (by omega) (by omega)
              rw [show t + 3 - 1 = t + 2 by omega] at h2
              omega
            have hm1_sh : cascadeShadow (t + 3) m₁ =
                Nat.choose (a - 1) (t + 2) + cascadeShadow (t + 2) (m₁ - Nat.choose (a - 1) (t + 3)) :=
              cascadeShadow_eq_of_bounds (k := t + 2) (m := m₁) (a := a - 1)
                (by omega) (by omega) (le_of_lt hm1_le) (by rwa [show a - 1 + 1 = a by omega])
            have hcond' : cascadeShadow (t + 2) (m₁ - Nat.choose (a - 1) (t + 3)) ≤ d := by omega
            have hrem_eq : m₀ + m₁ - Nat.choose a (t + 3) = d + (m₁ - Nat.choose (a - 1) (t + 3)) := by omega
            rw [hrem_eq]
            have h2 := ih (by omega) d (m₁ - Nat.choose (a - 1) (t + 3)) hcond'
            exact h2

/-! ## Section 4: Exact Kruskal–Katona Theorem (1963 / 1968) & Colex Optimality -/

/-- **The Exact Kruskal–Katona Shadow Theorem (1963 / 1968)** (proved 100% from scratch):
    For every `k ≥ 1` and every `k`-uniform family `𝒜` of finite sets of naturals,
    `cascadeShadow k 𝒜.card ≤ (shadow 𝒜).card`. -/
theorem kruskal_katona_cascade :
    ∀ (k : ℕ), 1 ≤ k → ∀ (𝒜 : Finset (Finset ℕ)), IsUniform k 𝒜 →
      cascadeShadow k 𝒜.card ≤ (shadow 𝒜).card := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ r ih =>
    intro _
    -- Strong induction on `n = 𝒜.card`!
    suffices h : ∀ n : ℕ, ∀ 𝒜 : Finset (Finset ℕ), 𝒜.card = n → IsUniform (r + 1) 𝒜 →
        cascadeShadow (r + 1) n ≤ (shadow 𝒜).card from
      fun 𝒜 hU => h 𝒜.card 𝒜 rfl hU
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro 𝒜 hn hU𝒜
      by_cases hn0 : n = 0
      · subst hn0; rw [cascadeShadow_zero]; exact Nat.zero_le _
      cases r with
      | zero =>
        obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < 𝒜.card)
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hU𝒜 A hA]; omega)
        simp only [cascadeShadow, hn0, ↓reduceIte]
        exact Finset.card_pos.mpr ⟨A.erase x, mem_shadow_iff.mpr ⟨A, hA, x, hx, rfl⟩⟩
      | succ s =>
        change cascadeShadow (s + 2) n ≤ (shadow 𝒜).card
        obtain ⟨ℬ, hUℬ, hlsℬ, hcardℬ, hshℬ⟩ := exists_leftShifted_compression 𝒜 hU𝒜
        obtain ⟨ℬ₀, ℬ₁, hU₀, hU₁, hsplit, hsub, hsh_ge⟩ := leftShifted_split hUℬ hlsℬ
        have hℬ₀_pos : 0 < ℬ₀.card := by
          by_contra h0; push Not at h0
          have hℬ₀_empty : ℬ₀ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
          have hℬ₁_pos : 0 < ℬ₁.card := by omega
          obtain ⟨A, hA⟩ := Finset.card_pos.mp hℬ₁_pos
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hU₁ A hA]; omega)
          have hmem : A.erase x ∈ ℬ₀ := hsub (mem_shadow_iff.mpr ⟨A, hA, x, hx, rfl⟩)
          rw [hℬ₀_empty] at hmem
          exact Finset.notMem_empty _ hmem
        have hℬ₁_lt : ℬ₁.card < n := by omega
        have h1 : cascadeShadow (s + 2) ℬ₁.card ≤ (shadow ℬ₁).card := ihn ℬ₁.card hℬ₁_lt ℬ₁ rfl hU₁
        have hcond : cascadeShadow (s + 2) ℬ₁.card ≤ ℬ₀.card :=
          le_trans h1 (Finset.card_le_card hsub)
        have h0 : cascadeShadow (s + 1) ℬ₀.card ≤ (shadow ℬ₀).card := ih (by omega) ℬ₀ hU₀
        have hsplit_ineq := cascadeShadow_split_le (s + 2) (by omega) ℬ₀.card ℬ₁.card hcond
        change cascadeShadow (s + 2) (ℬ₀.card + ℬ₁.card) ≤ ℬ₀.card + cascadeShadow (s + 1) ℬ₀.card at hsplit_ineq
        have hn_eq : n = ℬ₀.card + ℬ₁.card := by omega
        rw [hn_eq]
        omega

/-- Explicit colexicographic initial segment of size `m` of `k`-element subsets of `ℕ`. -/
noncomputable def colexInit : ℕ → ℕ → Finset (Finset ℕ)
  | 0, m => if m = 0 then ∅ else {∅}
  | k + 1, m =>
    if m = 0 then ∅
    else
      let a := cascadeTop (k + 1) m
      (Finset.range a).powersetCard (k + 1) ∪
        (colexInit k (m - Nat.choose a (k + 1))).image (fun B => insert a B)

/-- Exactness / tightness of Kruskal–Katona: `colexInit k m` is a `k`-uniform family of size `m`
    whose lower shadow has cardinality EXACTLY `cascadeShadow k m`! -/
theorem colexInit_props :
    ∀ (k : ℕ), 1 ≤ k → ∀ (m : ℕ),
      IsUniform k (colexInit k m) ∧
      (colexInit k m).card = m ∧
      (∀ A ∈ colexInit k m, ∀ x ∈ A, m > 0 → x < cascadeTop k m + 1) ∧
      (shadow (colexInit k m)).card = cascadeShadow k m := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ r ih =>
    intro _ m
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨fun A hA => by simp [colexInit] at hA, by simp [colexInit],
        fun A hA => by simp [colexInit] at hA, by simp [colexInit, shadow, cascadeShadow_zero]⟩
    obtain ⟨ha_ge, hle, hlt⟩ := cascadeTop_spec (k := r + 1) (m := m) (by omega) (by omega)
    set a := cascadeTop (r + 1) m
    cases r with
    | zero =>
      -- `k = 1`: `a = m` (`choose a 1 = m < a + 1`), so `colexInit 1 m = powersetCard 1 (range m)`!
      have ha_eq : a = m := by simp at hle hlt; omega
      have hrem : m - Nat.choose a 1 = 0 := by simp [ha_eq]
      have hci : colexInit 1 m = (Finset.range m).powersetCard 1 := by
        simp [colexInit, hm0, a, ha_eq]
      rw [hci]
      refine ⟨fun A hA => (Finset.mem_powersetCard.mp hA).2,
        by rw [Finset.card_powersetCard, Finset.card_range, Nat.choose_one_right],
        fun A hA x hx _ => by
          have hx' := (Finset.mem_powersetCard.mp hA).1 hx
          rw [Finset.mem_range] at hx'; omega, ?_⟩
      have hsh : shadow ((Finset.range m).powersetCard 1) = {∅} := by
        ext B; simp only [mem_shadow_iff, Finset.mem_singleton, Finset.mem_powersetCard]
        constructor
        · rintro ⟨A, ⟨_, hA1⟩, x, hx, rfl⟩
          rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hx, hA1]
        · rintro rfl
          refine ⟨{0}, ⟨by simp; omega, by simp⟩, 0, Finset.mem_singleton_self 0, by simp⟩
      rw [hsh, Finset.card_singleton]; simp [cascadeShadow, hm0]
    | succ s =>
      change Nat.choose a (s + 2) ≤ m at hle
      change m < Nat.choose (a + 1) (s + 2) at hlt
      set rem := m - Nat.choose a (s + 2)
      obtain ⟨hU_rem, hcard_rem, hbound_rem, hsh_rem⟩ := ih (by omega) rem
      have hrem_lt : rem < Nat.choose a (s + 1) := by
        have hpas : Nat.choose (a + 1) (s + 2) = Nat.choose a (s + 1) + Nat.choose a (s + 2) :=
          choose_succ a (s + 1)
        dsimp only [rem]; omega
      -- Every element in every set of `colexInit (s + 1) rem` is `< a`!
      have hlt_a : ∀ B ∈ colexInit (s + 1) rem, ∀ x ∈ B, x < a := by
        intro B hB x hx
        have hrem_pos : 0 < rem := by
          by_contra h0; push Not at h0
          have hrem0 : rem = 0 := Nat.eq_zero_of_le_zero h0
          rw [hrem0] at hB; simp [colexInit] at hB
        obtain ⟨_, hle_r, _⟩ := cascadeTop_spec (k := s + 1) (m := rem) (by omega) hrem_pos
        have ha_r_lt : cascadeTop (s + 1) rem < a := by
          by_contra hge; push Not at hge
          have := Nat.choose_le_choose (s + 1) hge; omega
        have := hbound_rem B hB x hx hrem_pos
        omega
      let P1 := (Finset.range a).powersetCard (s + 2)
      let P2 := (colexInit (s + 1) rem).image (fun B => insert a B)
      have hci : colexInit (s + 2) m = P1 ∪ P2 := by simp [colexInit, hm0, a, rem, P1, P2]
      have hdisj : Disjoint P1 P2 := by
        rw [Finset.disjoint_left]
        intro A hA1 hA2
        rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
        have ha_in : a ∈ Finset.range a := (Finset.mem_powersetCard.mp hA1).1 (Finset.mem_insert_self a B)
        rw [Finset.mem_range] at ha_in; omega
      have hcard_P2 : P2.card = rem := by
        rw [← hcard_rem]
        apply Finset.card_image_of_injOn
        intro B₁ hB₁ B₂ hB₂ hEq
        have ha1 : a ∉ B₁ := fun h => (lt_irrefl a) (hlt_a B₁ hB₁ a h)
        have ha2 : a ∉ B₂ := fun h => (lt_irrefl a) (hlt_a B₂ hB₂ a h)
        have hrec := congrArg (fun S => S.erase a) hEq
        rwa [Finset.erase_insert ha1, Finset.erase_insert ha2] at hrec
      -- Compute `shadow (P1 ∪ P2) = (range a).powersetCard (s + 1) ∪ (shadow (colexInit (s+1) rem)).image (insert a)`!
      let Q1 := (Finset.range a).powersetCard (s + 1)
      let Q2 := (shadow (colexInit (s + 1) rem)).image (fun C => insert a C)
      have hsh_eq : shadow (P1 ∪ P2) = Q1 ∪ Q2 := by
        ext D; simp only [Finset.mem_union]
        constructor
        · intro hD
          rcases mem_shadow_iff.mp hD with ⟨A, hA, x, hxA, rfl⟩
          rcases Finset.mem_union.mp hA with hA1 | hA2
          · left
            have hA1' := Finset.mem_powersetCard.mp hA1
            refine Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans (Finset.erase_subset x A) hA1'.1, ?_⟩
            rw [Finset.card_erase_of_mem hxA, hA1'.2]; omega
          · rcases Finset.mem_image.mp hA2 with ⟨B, hB, rfl⟩
            have ha_not : a ∉ B := fun h => (lt_irrefl a) (hlt_a B hB a h)
            by_cases hxa : x = a
            · subst hxa
              rw [Finset.erase_insert ha_not]
              left
              exact Finset.mem_powersetCard.mpr
                ⟨fun y hy => Finset.mem_range.mpr (hlt_a B hB y hy), hU_rem B hB⟩
            · right
              have hxB : x ∈ B := (Finset.mem_insert.mp hxA).resolve_left hxa
              refine Finset.mem_image.mpr ⟨B.erase x, mem_shadow_iff.mpr ⟨B, hB, x, hxB, rfl⟩, ?_⟩
              ext y; simp only [Finset.mem_insert, Finset.mem_erase]
              by_cases hya : y = a
              · subst hya; simp [Ne.symm hxa]
              · simp [hya]
        · rintro (hD1 | hD2)
          · have hD1' := Finset.mem_powersetCard.mp hD1
            have hcard_lt : D.card < (Finset.range a).card := by
              rw [hD1'.2, Finset.card_range]; omega
            obtain ⟨y, hy_r, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
            have hA1 : insert y D ∈ P1 := Finset.mem_powersetCard.mpr
              ⟨Finset.insert_subset hy_r hD1'.1, by rw [Finset.card_insert_of_notMem hy_not, hD1'.2]⟩
            exact mem_shadow_iff.mpr ⟨insert y D, Finset.mem_union_left _ hA1,
              y, Finset.mem_insert_self y D, Finset.erase_insert hy_not⟩
          · rcases Finset.mem_image.mp hD2 with ⟨C, hC, rfl⟩
            rcases mem_shadow_iff.mp hC with ⟨B, hB, x, hxB, rfl⟩
            have hxa : x ≠ a := ne_of_lt (hlt_a B hB x hxB)
            have hA2 : insert a B ∈ P2 := Finset.mem_image.mpr ⟨B, hB, rfl⟩
            have heq : (insert a B).erase x = insert a (B.erase x) := by
              ext y; simp only [Finset.mem_insert, Finset.mem_erase]
              by_cases hya : y = a
              · subst hya; simp [Ne.symm hxa]
              · simp [hya]
            exact mem_shadow_iff.mpr ⟨insert a B, Finset.mem_union_right _ hA2,
              x, Finset.mem_insert_of_mem hxB, heq⟩
      have hQdisj : Disjoint Q1 Q2 := by
        rw [Finset.disjoint_left]
        intro D hD1 hD2
        rcases Finset.mem_image.mp hD2 with ⟨C, _, rfl⟩
        have ha_in : a ∈ Finset.range a := (Finset.mem_powersetCard.mp hD1).1 (Finset.mem_insert_self a C)
        rw [Finset.mem_range] at ha_in; omega
      have hcard_Q2 : Q2.card = (shadow (colexInit (s + 1) rem)).card := by
        apply Finset.card_image_of_injOn
        intro C₁ hC₁ C₂ hC₂ hEq
        have ha_not : ∀ C ∈ shadow (colexInit (s + 1) rem), a ∉ C := fun C hC haC => by
          rcases mem_shadow_iff.mp hC with ⟨B, hB, _, _, rfl⟩
          exact lt_irrefl a (hlt_a B hB a (Finset.mem_of_mem_erase haC))
        have hrec := congrArg (fun S => S.erase a) hEq
        rwa [Finset.erase_insert (ha_not C₁ hC₁), Finset.erase_insert (ha_not C₂ hC₂)] at hrec
      rw [hci]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro A hA
        rcases Finset.mem_union.mp hA with hA1 | hA2
        · exact (Finset.mem_powersetCard.mp hA1).2
        · rcases Finset.mem_image.mp hA2 with ⟨B, hB, rfl⟩
          have ha_not : a ∉ B := fun h => lt_irrefl a (hlt_a B hB a h)
          rw [Finset.card_insert_of_notMem ha_not, hU_rem B hB]
      · rw [Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard, Finset.card_range, hcard_P2]
        omega
      · intro A hA x hx _
        rcases Finset.mem_union.mp hA with hA1 | hA2
        · have hx' := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hA1).1 hx); omega
        · rcases Finset.mem_image.mp hA2 with ⟨B, hB, rfl⟩
          rcases Finset.mem_insert.mp hx with rfl | hxB
          · omega
          · have := hlt_a B hB x hxB; omega
      · rw [hsh_eq, Finset.card_union_of_disjoint hQdisj, Finset.card_powersetCard, Finset.card_range,
            hcard_Q2, hsh_rem, cascadeShadow_eq_of_bounds (by omega) (by omega) hle hlt]

/-- **Colexicographic Initial-Segment Optimality (Kruskal 1963 / Katona 1968)**:
    Among all `k`-uniform families of a given cardinality `|𝒜|`, the colexicographic initial
    segment `colexInit k |𝒜|` minimizes the lower shadow cardinality. -/
theorem kruskal_katona_colex_optimal {k : ℕ} (hk : 1 ≤ k) {𝒜 : Finset (Finset ℕ)}
    (hU : IsUniform k 𝒜) :
    (shadow (colexInit k 𝒜.card)).card ≤ (shadow 𝒜).card := by
  rw [(colexInit_props k hk 𝒜.card).2.2.2]
  exact kruskal_katona_cascade k hk 𝒜 hU

/-! ## Section 5: Lovász's Real-Binomial Shadow Theorem (1979) & Iterated Shadows -/

/-- Real generalized binomial coefficient `realChoose x k = x (x - 1) ⋯ (x - k + 1) / k!`. -/
noncomputable def realChoose (x : ℝ) (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k, (x - (i : ℝ))) / (Nat.factorial k : ℝ)

lemma realChoose_zero (x : ℝ) : realChoose x 0 = 1 := by simp [realChoose]

lemma realChoose_pascal (x : ℝ) (k : ℕ) :
    realChoose x (k + 1) = realChoose (x - 1) (k + 1) + realChoose (x - 1) k := by
  unfold realChoose
  have hshift : ∏ i ∈ Finset.range k, (x - 1 - (i : ℝ)) = ∏ i ∈ Finset.range k, (x - ((i + 1 : ℕ) : ℝ)) :=
    Finset.prod_congr rfl fun i _ => by push_cast; ring
  have hprod_x : ∏ i ∈ Finset.range (k + 1), (x - (i : ℝ)) =
      x * ∏ i ∈ Finset.range k, (x - 1 - (i : ℝ)) := by
    rw [Finset.prod_range_succ', hshift]; simp [mul_comm]
  have hprod_xm1 : ∏ i ∈ Finset.range (k + 1), (x - 1 - (i : ℝ)) =
      (x - ((k + 1 : ℕ) : ℝ)) * ∏ i ∈ Finset.range k, (x - 1 - (i : ℝ)) := by
    rw [Finset.prod_range_succ]; push_cast; ring
  rw [hprod_x, hprod_xm1, Nat.factorial_succ]
  have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hfk, hk1]
  ring

lemma realChoose_pos {x : ℝ} {k : ℕ} (hx : (k : ℝ) ≤ x) : 0 < realChoose x k := by
  unfold realChoose
  apply div_pos
  · exact Finset.prod_pos fun i hi => by
      have hi' : (i : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hi)
      linarith
  · exact Nat.cast_pos.mpr (Nat.factorial_pos k)

/-- **Lovász's Real-Binomial Shadow Theorem (1979)** (proved 100% from scratch):
    For every `k ≥ 1`, every real `x ≥ k`, and every `k`-uniform family `𝒜`:
    if `realChoose x k ≤ 𝒜.card`, then `realChoose x (k - 1) ≤ (shadow 𝒜).card`. -/
theorem lovasz_shadow_theorem :
    ∀ (k : ℕ), 1 ≤ k → ∀ (x : ℝ), (k : ℝ) ≤ x → ∀ (𝒜 : Finset (Finset ℕ)),
      IsUniform k 𝒜 → realChoose x k ≤ (𝒜.card : ℝ) →
      realChoose x (k - 1) ≤ ((shadow 𝒜).card : ℝ) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ r ih =>
    intro _
    suffices h : ∀ n : ℕ, ∀ (x : ℝ), ((r + 1 : ℕ) : ℝ) ≤ x → ∀ (𝒜 : Finset (Finset ℕ)),
        𝒜.card = n → IsUniform (r + 1) 𝒜 → realChoose x (r + 1) ≤ (n : ℝ) →
        realChoose x r ≤ ((shadow 𝒜).card : ℝ) from
      fun x hx 𝒜 hU hge => by simpa only [Nat.add_sub_cancel] using h 𝒜.card x hx 𝒜 rfl hU hge
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro x hx 𝒜 hn hU𝒜 hge
      have hpos_ch : 0 < realChoose x (r + 1) := realChoose_pos hx
      have hn_pos : 0 < n := by
        by_contra h0; push Not at h0
        have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0
        rw [hn0, Nat.cast_zero] at hge; linarith
      cases r with
      | zero =>
        rw [realChoose_zero]
        obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < 𝒜.card)
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [hU𝒜 A hA]; omega)
        have h1 : 1 ≤ (shadow 𝒜).card := Finset.card_pos.mpr
          ⟨A.erase y, mem_shadow_iff.mpr ⟨A, hA, y, hy, rfl⟩⟩
        exact_mod_cast h1
      | succ s =>
        obtain ⟨ℬ, hUℬ, hlsℬ, hcardℬ, hshℬ⟩ := exists_leftShifted_compression 𝒜 hU𝒜
        obtain ⟨ℬ₀, ℬ₁, hU₀, hU₁, hsplit, hsub, hsh_ge⟩ := leftShifted_split hUℬ hlsℬ
        have hℬ₀_pos : 0 < ℬ₀.card := by
          by_contra h0; push Not at h0
          have hℬ₀_empty : ℬ₀ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
          have hℬ₁_pos : 0 < ℬ₁.card := by omega
          obtain ⟨A, hA⟩ := Finset.card_pos.mp hℬ₁_pos
          obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [hU₁ A hA]; omega)
          have hmem : A.erase y ∈ ℬ₀ := hsub (mem_shadow_iff.mpr ⟨A, hA, y, hy, rfl⟩)
          rw [hℬ₀_empty] at hmem; exact Finset.notMem_empty _ hmem
        have hxm1 : ((s + 1 : ℕ) : ℝ) ≤ x - 1 := by push_cast at hx ⊢; linarith
        by_cases hcase : realChoose (x - 1) (s + 1) ≤ (ℬ₀.card : ℝ)
        · -- Case 1: `|ℬ₀| ≥ C(x - 1, s + 1)` ⇒ apply IH on `s + 1`!
          have hsh0 := ih (by omega) (x - 1) hxm1 ℬ₀ hU₀ hcase
          simp only [Nat.add_sub_cancel] at hsh0
          rw [realChoose_pascal x s]
          have hle1 : (ℬ₀.card : ℝ) + ((shadow ℬ₀).card : ℝ) ≤ ((shadow ℬ).card : ℝ) := by
            exact_mod_cast hsh_ge
          have hle2 : ((shadow ℬ).card : ℝ) ≤ ((shadow 𝒜).card : ℝ) := by exact_mod_cast hshℬ
          linarith
        · -- Case 2: `|ℬ₀| < C(x - 1, s + 1)` ⇒ `|ℬ₁| > C(x - 1, s + 2)` ⇒ contradiction via `|∂ℬ₁| ≤ |ℬ₀|`!
          push Not at hcase
          have hpas := realChoose_pascal x (s + 1)
          have hn_cast : (n : ℝ) = (ℬ₀.card : ℝ) + (ℬ₁.card : ℝ) := by exact_mod_cast (by omega : n = ℬ₀.card + ℬ₁.card)
          have hℬ₁_gt : realChoose (x - 1) (s + 2) < (ℬ₁.card : ℝ) := by linarith
          -- If `x - 1 < s + 2`, then `|ℬ₁| ≥ 1`, Wait: check `x - 1 ≥ s + 2` vs `x - 1 < s + 2`!
          by_cases hx2 : ((s + 2 : ℕ) : ℝ) ≤ x - 1
          · have hℬ₁_lt : ℬ₁.card < n := by omega
            have hsh1 := ihn ℬ₁.card hℬ₁_lt (x - 1) hx2 ℬ₁ rfl hU₁ (le_of_lt hℬ₁_gt)
            have hle_sub : ((shadow ℬ₁).card : ℝ) ≤ (ℬ₀.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
            linarith
          · -- When `s + 2 ≤ x < s + 3`: `realChoose (x - 1) (s + 1) ≤ (s + 2)`? Wait: check `ℬ₁ ≠ ∅`!
            -- Even simpler: since `s + 2 ≤ x < s + 3`, `realChoose (x - 1) (s + 2) ≤ 0`? NO, `0 ≤ x - 1 - (s + 1) < 1`!
            -- Actually `x - 1 ≥ s + 1`, so `∏_{i=0}^{s+1} (x - 1 - i) ≥ 0`, hence `ℬ₁.card > 0`, so `ℬ₁` is nonempty!
            -- Any nonempty `(s + 2)`-uniform family has `|∂ℬ₁| ≥ s + 2` (by taking one set `A ∈ ℬ₁`),
            -- while `realChoose (x - 1) (s + 1) < realChoose (s + 2) (s + 1) = s + 2`!
            push Not at hx2
            have hnonneg : 0 ≤ realChoose (x - 1) (s + 2) := by
              unfold realChoose
              apply div_nonneg
              · exact Finset.prod_nonneg fun i hi => by
                  have hi' : i ≤ s + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                  have hiR : (i : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hi'
                  linarith
              · positivity
            have hℬ₁_pos : 0 < ℬ₁.card := by
              by_contra h0; push Not at h0
              have h0' : ℬ₁.card = 0 := Nat.eq_zero_of_le_zero h0
              rw [h0', Nat.cast_zero] at hℬ₁_gt; linarith
            obtain ⟨A, hA⟩ := Finset.card_pos.mp hℬ₁_pos
            have hsh1_ge : s + 2 ≤ (shadow ℬ₁).card := by
              have hsubA : A.image (fun y => A.erase y) ⊆ shadow ℬ₁ := fun B hB => by
                rcases Finset.mem_image.mp hB with ⟨y, hy, rfl⟩
                exact mem_shadow_iff.mpr ⟨A, hA, y, hy, rfl⟩
              have hinj : (A.image (fun y => A.erase y)).card = A.card := by
                apply Finset.card_image_of_injOn
                intro y hy z hz hyz
                dsimp only at hyz
                by_contra hne
                have hy_in : y ∈ A.erase z := Finset.mem_erase.mpr ⟨hne, hy⟩
                rw [← hyz] at hy_in
                exact Finset.notMem_erase y A hy_in
              have hle := Finset.card_le_card hsubA
              rw [hinj, hU₁ A hA] at hle
              exact hle
            have hch_lt : realChoose (x - 1) (s + 1) < ((s + 2 : ℕ) : ℝ) := by
              unfold realChoose
              have hprod_lt : (∏ i ∈ Finset.range (s + 1), (x - 1 - (i : ℝ))) <
                  (∏ i ∈ Finset.range (s + 1), (((s + 2 : ℕ) : ℝ) - (i : ℝ))) := by
                have hgen : ∀ q : ℕ, 1 ≤ q → q ≤ s + 1 →
                    (∏ i ∈ Finset.range q, (x - 1 - (i : ℝ))) <
                      (∏ i ∈ Finset.range q, (((s + 2 : ℕ) : ℝ) - (i : ℝ))) := by
                  intro q
                  induction q with
                  | zero => intro hq; omega
                  | succ r ihr =>
                    intro _ hr
                    cases r with
                    | zero =>
                      rw [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
                        Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
                      simp only [Nat.cast_zero, sub_zero]
                      exact hx2
                    | succ u =>
                      conv_lhs => rw [Finset.prod_range_succ]
                      conv_rhs => rw [Finset.prod_range_succ]
                      have h1 := ihr (by omega) (by omega)
                      have hnn1 : 0 ≤ ∏ i ∈ Finset.range (u + 1), (x - 1 - (i : ℝ)) :=
                        Finset.prod_nonneg fun i hi => by
                          have : (i : ℝ) ≤ ((s + 1 : ℕ) : ℝ) :=
                            Nat.cast_le.mpr (le_trans (Nat.le_of_lt (Finset.mem_range.mp hi)) (by omega))
                          linarith
                      have hpos2 : 0 < (((s + 2 : ℕ) : ℝ) - ((u + 1 : ℕ) : ℝ)) := by
                        have : ((u + 1 : ℕ) : ℝ) < ((s + 2 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
                        linarith
                      have hlt2 : x - 1 - ((u + 1 : ℕ) : ℝ) < ((s + 2 : ℕ) : ℝ) - ((u + 1 : ℕ) : ℝ) := by linarith
                      have hnn2 : 0 ≤ x - 1 - ((u + 1 : ℕ) : ℝ) := by
                        have : ((u + 1 : ℕ) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
                        linarith
                      exact mul_lt_mul' (le_of_lt h1) hlt2 hnn2 (lt_of_le_of_lt hnn1 h1)
                exact hgen (s + 1) (by omega) le_rfl
              have hprod_eq : (∏ i ∈ Finset.range (s + 1), (((s + 2 : ℕ) : ℝ) - (i : ℝ))) =
                  ((Nat.factorial (s + 2) : ℕ) : ℝ) := by
                have hnat : ∀ m : ℕ, (∏ i ∈ Finset.range m, (((m + 1 : ℕ) : ℝ) - (i : ℝ))) =
                    (Nat.factorial (m + 1) : ℝ) := by
                  intro m
                  induction m with
                  | zero => simp
                  | succ q ihq =>
                    rw [Finset.prod_range_succ', Nat.factorial_succ]
                    have hshift : ∏ i ∈ Finset.range q, (((q + 2 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) =
                        ∏ i ∈ Finset.range q, (((q + 1 : ℕ) : ℝ) - (i : ℝ)) :=
                      Finset.prod_congr rfl fun i _ => by push_cast; ring
                    rw [hshift, ihq]; push_cast; ring
                exact hnat (s + 1)
              rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (s + 1)))]
              rw [hprod_eq, Nat.factorial_succ] at hprod_lt
              push_cast at hprod_lt ⊢
              linarith
            have hle_sub : ((s + 2 : ℕ) : ℝ) ≤ (ℬ₀.card : ℝ) := by
              exact_mod_cast le_trans hsh1_ge (Finset.card_le_card hsub)
            linarith

/-- **Iterated Lovász Shadow Inequality**:
    For `r < k`, `x ≥ k`, and `realChoose x k ≤ |𝒜|`, the `r`-th iterated lower shadow
    satisfies `realChoose x (k - r) ≤ |∂^r 𝒜|`. -/
theorem lovasz_iterated_shadow :
    ∀ (r k : ℕ), r < k → ∀ (x : ℝ), (k : ℝ) ≤ x → ∀ (𝒜 : Finset (Finset ℕ)),
      IsUniform k 𝒜 → realChoose x k ≤ (𝒜.card : ℝ) →
      realChoose x (k - r) ≤ ((shadow^[r] 𝒜).card : ℝ) := by
  intro r
  induction r with
  | zero =>
    intro k _ x _ 𝒜 _ hge
    simpa using hge
  | succ m ih =>
    intro k hrk x hx 𝒜 hU hge
    have hk1 : 1 ≤ k := by omega
    have hstep1 := lovasz_shadow_theorem k hk1 x hx 𝒜 hU hge
    have hU1 : IsUniform (k - 1) (shadow 𝒜) := by
      cases k with
      | zero => omega
      | succ t => exact shadow_uniform hU
    have hx1 : ((k - 1 : ℕ) : ℝ) ≤ x := by
      have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
      linarith
    have hnext := ih (k - 1) (by omega) x hx1 (shadow 𝒜) hU1 hstep1
    rw [Function.iterate_succ_apply]
    rwa [show k - 1 - m = k - (m + 1) by omega] at hnext

end KruskalKatonaShadow
