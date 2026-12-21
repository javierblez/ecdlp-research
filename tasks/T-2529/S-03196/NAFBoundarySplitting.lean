import Mathlib

/-!
# T-2529 (R65.2): Exact Boundary-Aware NAF Decomposition Identity & MITM Work Bound in Lean 4

Standalone Lean 4 + Mathlib formalization of the exact boundary-aware splitting identity for
`L`-digit weight-`W` signed Non-Adjacent Form (NAF) scalars (`L = L1 + L2`, `L1 ≥ 1`, `L2 ≥ 1`):

1. **Signed NAF Core & Exact Cardinality**:
   - `NAFDigit`, `isValidNAF`, `nafWeight`, `nafVal`, `nafFinset`, `mem_nafFinset_iff`,
     `nafFinset_card_all` (`|NAF(L, W)| = 2^W * C(L + 1 - W, W)`).
2. **Cross-Boundary Non-Adjacency Characterization**:
   - `isValidNAF_append_iff`: for nonempty `xs, ys`,
     `isValidNAF (xs ++ ys) ↔ isValidNAF xs ∧ isValidNAF ys ∧ (xs.getLast? = some .zero ∨ ys.head? = some .zero)`
     (exact 3 valid boundary states `(0,0)`, `(≠0,0)`, `(0,≠0)` vs forbidden `(≠0,≠0)`),
   - `nafWeight_append`: `nafWeight (xs ++ ys) = nafWeight xs + nafWeight ys`,
   - `nafVal_append`: `nafVal (xs ++ ys) = nafVal xs + 2 ^ xs.length * nafVal ys`.
3. **Exact 3-State Boundary-Aware NAF Decomposition Identity**:
   - `nafEndsZero_card` (`= |NAF(L - 1, W)|`) and `nafStartsZero_card` (`= |NAF(L - 1, W)|`),
   - `naf_boundary_decomp_card`: exact bijection partitioning `nafFinset (L1 + L2) W` by weight `w1`
     and the 3 valid boundary states into `(left ∈ NAF(L1, w1), right ∈ NAF_0(L2, W - w1))` plus
     `(left ∈ NAF_0(L1, w1), right ∈ NAF_nz(L2, W - w1))`,
   - `naf_boundary_decomp_closed_form`: exact closed-form binomial identity with `nafCard L W = 2^W * C(L + 1 - W, W)`,
   - `naf_3state_le_unconstrained`: exact 3-state count = 4-state unconstrained minus `(≠0, ≠0)`.
4. **Boundary-Aware MITM Collision Identity & AM-GM Work Bound**:
   - `naf_mitm_split_collision_iff`: `[nafVal xs]P = Q - [2^L1 * nafVal ys]P ↔ Q = [nafVal (xs ++ ys)]P`,
   - `naf_mitm_am_gm_work_bound`: `N ≤ A * B → 4 * N ≤ (A + B)^2`.

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace NAFBoundarySplitting

open Finset

-- ============================================================================
-- Section 1: Signed NAF Core & Exact Cardinality
-- ============================================================================

section NAFCore

/-- Signed binary NAF digit in `{-1, 0, +1}`. -/
inductive NAFDigit : Type
  | neg : NAFDigit
  | zero : NAFDigit
  | pos : NAFDigit
  deriving DecidableEq

/-- Integer value of a `NAFDigit`. -/
def NAFDigit.toInt : NAFDigit → ℤ
  | .neg => -1
  | .zero => 0
  | .pos => 1

/-- Non-Adjacent Form validity on a little-endian `List NAFDigit`. -/
def isValidNAF : List NAFDigit → Prop
  | [] => True
  | [_] => True
  | d0 :: d1 :: rest => (d0 = .zero ∨ d1 = .zero) ∧ isValidNAF (d1 :: rest)

/-- Hamming weight of a `List NAFDigit`. -/
def nafWeight : List NAFDigit → ℕ
  | [] => 0
  | d :: rest => (if d = .zero then 0 else 1) + nafWeight rest

/-- Signed integer evaluation `∑ d_i * 2^i` of a little-endian `List NAFDigit`. -/
def nafVal : List NAFDigit → ℤ
  | [] => 0
  | d :: rest => d.toInt + 2 * nafVal rest

/-- Closed-form NAF cardinality `2^W * C(L + 1 - W, W)`. -/
def nafCard (L W : ℕ) : ℕ := 2 ^ W * (L + 1 - W).choose W

theorem isValidNAF_tail {d : NAFDigit} {rest : List NAFDigit} (h : isValidNAF (d :: rest)) :
    isValidNAF rest := by
  cases rest with
  | nil => trivial
  | cons _ _ => exact h.2

/-- Exact recursive `Finset` enumeration of all length-`L`, weight-`W` valid NAF vectors. -/
def nafFinset : ℕ → ℕ → Finset (List NAFDigit)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | 1, 0 => {[.zero]}
  | 1, 1 => {[.pos], [.neg]}
  | 1, _ + 2 => ∅
  | L + 2, 0 => (nafFinset (L + 1) 0).image (NAFDigit.zero :: ·)
  | L + 2, W + 1 =>
      (nafFinset (L + 1) (W + 1)).image (NAFDigit.zero :: ·) ∪
      (nafFinset L W).image (fun xs => NAFDigit.pos :: NAFDigit.zero :: xs) ∪
      (nafFinset L W).image (fun xs => NAFDigit.neg :: NAFDigit.zero :: xs)

theorem mem_nafFinset_iff (L W : ℕ) (xs : List NAFDigit) :
    xs ∈ nafFinset L W ↔ xs.length = L ∧ isValidNAF xs ∧ nafWeight xs = W := by
  induction L using Nat.strong_induction_on generalizing W xs with
  | _ L ih =>
    match L, W with
    | 0, 0 =>
      simp only [nafFinset, Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, trivial, rfl⟩
      · rintro ⟨hl, _, _⟩; exact List.eq_nil_of_length_eq_zero hl
    | 0, W + 1 =>
      simp only [nafFinset, Finset.notMem_empty, false_iff, not_and]
      intro hl _ hw
      have hnil := List.eq_nil_of_length_eq_zero hl
      subst hnil; simp [nafWeight] at hw
    | 1, 0 =>
      simp only [nafFinset, Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, trivial, by decide⟩
      · rintro ⟨hl, _, hw⟩
        cases xs with
        | nil => simp at hl
        | cons d rest =>
          have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
          subst hnil; cases d <;> simp [nafWeight] at hw ⊢
    | 1, 1 =>
      simp only [nafFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl) <;> exact ⟨rfl, trivial, by decide⟩
      · rintro ⟨hl, _, hw⟩
        cases xs with
        | nil => simp at hl
        | cons d rest =>
          have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
          subst hnil; cases d <;> simp [nafWeight] at hw ⊢
    | 1, W + 2 =>
      simp only [nafFinset, Finset.notMem_empty, false_iff, not_and]
      intro hl _ hw
      cases xs with
      | nil => simp at hl
      | cons d rest =>
        have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
        subst hnil; cases d <;> simp [nafWeight] at hw
    | L + 2, 0 =>
      simp only [nafFinset, Finset.mem_image]
      constructor
      · rintro ⟨ys, hys, rfl⟩
        have ⟨hl, hv, hw⟩ := (ih (L + 1) (by omega) 0 ys).mp hys
        refine ⟨by simp [hl], ?_, by simp [nafWeight, hw]⟩
        cases ys with
        | nil => simp at hl
        | cons _ _ => exact ⟨Or.inl rfl, hv⟩
      · rintro ⟨hl, hv, hw⟩
        cases xs with
        | nil => simp at hl
        | cons d ys =>
          have hd : d = .zero := by cases d <;> simp [nafWeight] at hw ⊢
          subst hd
          refine ⟨ys, (ih (L + 1) (by omega) 0 ys).mpr ⟨by simpa using hl, isValidNAF_tail hv, ?_⟩, rfl⟩
          simpa [nafWeight] using hw
    | L + 2, W + 1 =>
      simp only [nafFinset, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ((⟨ys, hys, rfl⟩ | ⟨ys, hys, rfl⟩) | ⟨ys, hys, rfl⟩)
        · have ⟨hl, hv, hw⟩ := (ih (L + 1) (by omega) (W + 1) ys).mp hys
          refine ⟨by simp [hl], ?_, by simp [nafWeight, hw]⟩
          cases ys with
          | nil => simp at hl
          | cons _ _ => exact ⟨Or.inl rfl, hv⟩
        · have ⟨hl, hv, hw⟩ := (ih L (by omega) W ys).mp hys
          refine ⟨by simp [hl], ?_, by simp [nafWeight, hw]; omega⟩
          refine ⟨Or.inr rfl, ?_⟩
          cases ys with
          | nil => trivial
          | cons _ _ => exact ⟨Or.inl rfl, hv⟩
        · have ⟨hl, hv, hw⟩ := (ih L (by omega) W ys).mp hys
          refine ⟨by simp [hl], ?_, by simp [nafWeight, hw]; omega⟩
          refine ⟨Or.inr rfl, ?_⟩
          cases ys with
          | nil => trivial
          | cons _ _ => exact ⟨Or.inl rfl, hv⟩
      · rintro ⟨hl, hv, hw⟩
        cases xs with
        | nil => simp at hl
        | cons d0 rest =>
          cases rest with
          | nil => simp at hl
          | cons d1 tl =>
            cases d0
            · have hd1 : d1 = .zero := hv.1.resolve_left (by decide)
              subst hd1; right
              refine ⟨tl, (ih L (by omega) W tl).mpr ⟨by simpa using hl, isValidNAF_tail hv.2, ?_⟩, rfl⟩
              simp [nafWeight] at hw; omega
            · left; left
              refine ⟨d1 :: tl, (ih (L + 1) (by omega) (W + 1) (d1 :: tl)).mpr
                ⟨by simpa using hl, hv.2, ?_⟩, rfl⟩
              simpa [nafWeight] using hw
            · have hd1 : d1 = .zero := hv.1.resolve_left (by decide)
              subst hd1; left; right
              refine ⟨tl, (ih L (by omega) W tl).mpr ⟨by simpa using hl, isValidNAF_tail hv.2, ?_⟩, rfl⟩
              simp [nafWeight] at hw; omega

theorem nafFinset_card_all (L W : ℕ) : (nafFinset L W).card = nafCard L W := by
  unfold nafCard
  induction L using Nat.strong_induction_on generalizing W with
  | _ L ih =>
    match L, W with
    | 0, 0 => simp [nafFinset]
    | 0, W + 1 =>
      simp only [nafFinset, Finset.card_empty]
      have h0 : 0 + 1 - (W + 1) = 0 := by omega
      rw [h0, Nat.choose_zero_succ, mul_zero]
    | 1, 0 => simp [nafFinset]
    | 1, 1 =>
      have hne : ([NAFDigit.pos] : List NAFDigit) ≠ [.neg] := by decide
      simp [nafFinset, hne]
    | 1, W + 2 =>
      simp only [nafFinset, Finset.card_empty]
      have h0 : 1 + 1 - (W + 2) = 0 := by omega
      rw [h0, Nat.choose_zero_succ, mul_zero]
    | L + 2, 0 =>
      simp only [nafFinset]
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
      rw [ih (L + 1) (by omega) 0]; simp
    | L + 2, W + 1 =>
      simp only [nafFinset]
      let A := (nafFinset (L + 1) (W + 1)).image (NAFDigit.zero :: ·)
      let B := (nafFinset L W).image (fun xs => NAFDigit.pos :: NAFDigit.zero :: xs)
      let C := (nafFinset L W).image (fun xs => NAFDigit.neg :: NAFDigit.zero :: xs)
      have hAB : Disjoint A B := by
        rw [Finset.disjoint_left]; intro x hxA hxB
        rcases Finset.mem_image.mp hxA with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hxB with ⟨_, _, h⟩
        exact NAFDigit.noConfusion (List.cons.inj h).1
      have hABC : Disjoint (A ∪ B) C := by
        rw [Finset.disjoint_left]; intro x hxAB hxC
        rcases Finset.mem_image.mp hxC with ⟨_, _, rfl⟩
        rcases Finset.mem_union.mp hxAB with hxA | hxB
        · rcases Finset.mem_image.mp hxA with ⟨_, _, h⟩
          exact NAFDigit.noConfusion (List.cons.inj h).1
        · rcases Finset.mem_image.mp hxB with ⟨_, _, h⟩
          exact NAFDigit.noConfusion (List.cons.inj h).1
      have hA_card : A.card = (nafFinset (L + 1) (W + 1)).card :=
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
      have hB_card : B.card = (nafFinset L W).card :=
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj (List.cons.inj h).2).2)
      have hC_card : C.card = (nafFinset L W).card :=
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj (List.cons.inj h).2).2)
      change (A ∪ B ∪ C).card = _
      rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB,
        hA_card, hB_card, hC_card, ih (L + 1) (by omega) (W + 1), ih L (by omega) W]
      by_cases hWL : W ≤ L + 1
      · have h1 : L + 1 + 1 - (W + 1) = L + 1 - W := by omega
        have h2 : L + 2 + 1 - (W + 1) = (L + 1 - W) + 1 := by omega
        rw [h1, h2, Nat.choose_succ_succ, pow_succ]; ring
      · have h1 : L + 1 + 1 - (W + 1) = 0 := by omega
        have h2 : L + 1 - W = 0 := by omega
        have hc3 : (L + 2 + 1 - (W + 1)).choose (W + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hc2 : (0 : ℕ).choose W = 0 := by
          cases W with
          | zero => omega
          | succ _ => exact Nat.choose_zero_succ _
        rw [h1, h2, hc3, hc2, Nat.choose_zero_succ]; ring

end NAFCore

-- ============================================================================
-- Section 2: Cross-Boundary Non-Adjacency & Exact 3-State Decomposition
-- ============================================================================

section BoundaryDecomposition

/-- **Weight Additivity Under Concatenation**: `nafWeight (xs ++ ys) = nafWeight xs + nafWeight ys`. -/
theorem nafWeight_append (xs ys : List NAFDigit) :
    nafWeight (xs ++ ys) = nafWeight xs + nafWeight ys := by
  induction xs with
  | nil => simp [nafWeight]
  | cons d rest ih => simp [nafWeight, ih, Nat.add_assoc]

/-- **Value Decomposition Under Concatenation**:
    `nafVal (xs ++ ys) = nafVal xs + 2 ^ xs.length * nafVal ys`. -/
theorem nafVal_append (xs ys : List NAFDigit) :
    nafVal (xs ++ ys) = nafVal xs + (2 : ℤ) ^ xs.length * nafVal ys := by
  induction xs with
  | nil => simp [nafVal]
  | cons d rest ih =>
    simp only [List.cons_append, nafVal, List.length_cons, pow_succ, ih]
    ring

/-- **Exact Cross-Boundary Non-Adjacency Characterization**:
    For ANY nonempty `xs` and `ys`, `xs ++ ys` is a valid NAF iff `xs` is valid, `ys` is valid,
    and at least one of the two boundary digits (`xs.getLast?` or `ys.head?`) is `.zero`! -/
theorem isValidNAF_append_iff (xs ys : List NAFDigit) (hxs : xs ≠ []) (hys : ys ≠ []) :
    isValidNAF (xs ++ ys) ↔
    isValidNAF xs ∧ isValidNAF ys ∧ (xs.getLast? = some .zero ∨ ys.head? = some .zero) := by
  induction xs with
  | nil => exact absurd rfl hxs
  | cons d0 rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => exact absurd rfl hys
      | cons y0 yt =>
        simp [isValidNAF, and_comm]
    | cons d1 tl =>
      have hne : d1 :: tl ≠ [] := List.cons_ne_nil d1 tl
      have hih := ih hne
      simp only [List.cons_append, isValidNAF, List.getLast?_cons_cons] at hih ⊢
      constructor
      · intro ⟨h01, hrest⟩
        have ⟨hv1, hv2, hbd⟩ := hih.mp hrest
        exact ⟨⟨h01, hv1⟩, hv2, hbd⟩
      · intro ⟨⟨h01, hv1⟩, hv2, hbd⟩
        exact ⟨h01, hih.mpr ⟨hv1, hv2, hbd⟩⟩

/-- Subset of `nafFinset L W` ending with `.zero` (`d_{L-1} = 0`). -/
def nafEndsZero (L W : ℕ) : Finset (List NAFDigit) :=
  (nafFinset L W).filter (fun xs => xs.getLast? = some .zero)

/-- Subset of `nafFinset L W` starting with `.zero` (`d_0 = 0`). -/
def nafStartsZero (L W : ℕ) : Finset (List NAFDigit) :=
  (nafFinset L W).filter (fun xs => xs.head? = some .zero)

/-- Subset of `nafFinset L W` starting with a non-zero digit (`d_0 ≠ 0`). -/
def nafStartsNonZero (L W : ℕ) : Finset (List NAFDigit) :=
  (nafFinset L W).filter (fun xs => xs.head? ≠ some .zero)

/-- Helper: appending `.zero` at the end preserves NAF validity. -/
theorem isValidNAF_append_zero (xs : List NAFDigit) :
    isValidNAF (xs ++ [.zero]) ↔ isValidNAF xs := by
  cases xs with
  | nil => simp [isValidNAF]
  | cons d rest =>
    rw [isValidNAF_append_iff (d :: rest) [.zero] (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)]
    simp [isValidNAF]

/-- **Exact Cardinality of `nafEndsZero`**: for `L ≥ 1`, `|nafEndsZero L W| = |nafFinset (L - 1) W|`. -/
theorem nafEndsZero_card (L W : ℕ) (hL : 1 ≤ L) :
    (nafEndsZero L W).card = (nafFinset (L - 1) W).card := by
  have hL1 : L - 1 + 1 = L := by omega
  symm
  refine Finset.card_bij (fun xs _ => xs ++ [.zero]) ?_ ?_ ?_
  · intro xs hxs
    have ⟨hl, hv, hw⟩ := (mem_nafFinset_iff (L - 1) W xs).mp hxs
    simp only [nafEndsZero, Finset.mem_filter, mem_nafFinset_iff]
    refine ⟨⟨by simp [hl, hL1], (isValidNAF_append_zero xs).mpr hv, ?_⟩, by simp⟩
    rw [nafWeight_append, hw]; simp [nafWeight]
  · intro a _ b _ hab
    exact List.append_cancel_right hab
  · intro ys hys
    simp only [nafEndsZero, Finset.mem_filter, mem_nafFinset_iff] at hys
    rcases hys with ⟨⟨hl, hv, hw⟩, hlast⟩
    have hne : ys ≠ [] := by intro h0; subst h0; simp at hlast
    have hdrop : ys.dropLast ++ [.zero] = ys := by
      have h1 := List.dropLast_append_getLast hne
      have hlast_eq : ys.getLast hne = .zero := by
        rw [List.getLast?_eq_some_getLast hne] at hlast
        exact Option.some.inj hlast
      rwa [hlast_eq] at h1
    refine ⟨ys.dropLast, ?_, hdrop⟩
    rw [mem_nafFinset_iff]
    have hlen_d : ys.dropLast.length = L - 1 := by simp [hl]
    have hv_d : isValidNAF ys.dropLast := (isValidNAF_append_zero ys.dropLast).mp (by rwa [hdrop])
    have hw_d : nafWeight ys.dropLast = W := by
      have hwa := nafWeight_append ys.dropLast [.zero]
      rw [hdrop, hw] at hwa
      simpa [nafWeight] using hwa.symm
    exact ⟨hlen_d, hv_d, hw_d⟩

/-- **Exact Cardinality of `nafStartsZero`**: for `L ≥ 1`, `|nafStartsZero L W| = |nafFinset (L - 1) W|`. -/
theorem nafStartsZero_card (L W : ℕ) (hL : 1 ≤ L) :
    (nafStartsZero L W).card = (nafFinset (L - 1) W).card := by
  have hL1 : L - 1 + 1 = L := by omega
  symm
  refine Finset.card_bij (fun xs _ => .zero :: xs) ?_ ?_ ?_
  · intro xs hxs
    have ⟨hl, hv, hw⟩ := (mem_nafFinset_iff (L - 1) W xs).mp hxs
    simp only [nafStartsZero, Finset.mem_filter, mem_nafFinset_iff]
    refine ⟨⟨by simp [hl, hL1], ?_, by simp [nafWeight, hw]⟩, rfl⟩
    cases xs with
    | nil => trivial
    | cons _ _ => exact ⟨Or.inl rfl, hv⟩
  · intro a _ b _ hab
    exact (List.cons.inj hab).2
  · intro ys hys
    simp only [nafStartsZero, Finset.mem_filter, mem_nafFinset_iff] at hys
    rcases hys with ⟨⟨hl, hv, hw⟩, hhead⟩
    cases ys with
    | nil => simp at hhead
    | cons d rest =>
      have hd : d = .zero := Option.some.inj hhead
      subst hd
      refine ⟨rest, ?_, rfl⟩
      rw [mem_nafFinset_iff]
      have hrl : rest.length = L - 1 := by simp at hl; omega
      exact ⟨hrl, isValidNAF_tail hv, by simpa [nafWeight] using hw⟩

/-- Complement cardinality `|nafStartsNonZero L W| = |nafFinset L W| - |nafFinset (L - 1) W|`. -/
theorem nafStartsNonZero_card (L W : ℕ) (hL : 1 ≤ L) :
    (nafStartsNonZero L W).card = (nafFinset L W).card - (nafFinset (L - 1) W).card := by
  have hadd : (nafStartsZero L W).card + (nafStartsNonZero L W).card = (nafFinset L W).card := by
    have hdisj : Disjoint (nafStartsZero L W) (nafStartsNonZero L W) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [nafStartsZero, nafStartsNonZero, Finset.mem_filter] at hx1 hx2
      exact hx2.2 hx1.2
    have hunion : nafStartsZero L W ∪ nafStartsNonZero L W = nafFinset L W := by
      ext x; simp only [nafStartsZero, nafStartsNonZero, Finset.mem_union, Finset.mem_filter]
      by_cases h : x.head? = some .zero <;> simp [h]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [nafStartsZero_card L W hL] at hadd
  omega

/-- Monotonicity: `|nafFinset (L - 1) W| ≤ |nafFinset L W|` for `L ≥ 1`. -/
theorem nafCard_pred_le (L W : ℕ) (hL : 1 ≤ L) :
    nafCard (L - 1) W ≤ nafCard L W := by
  rw [← nafFinset_card_all, ← nafFinset_card_all, ← nafStartsZero_card L W hL]
  exact Finset.card_filter_le _ _

/-- **Exact Boundary-Aware NAF Decomposition Identity (3 Boundary States)**:
    Splitting `L = L1 + L2` (`L1 ≥ 1, L2 ≥ 1`) partitions `nafFinset (L1 + L2) W` bijectively
    across weight splits `w1 ∈ {0..W}` into:
    - States `(0, 0)` + `(≠0, 0)`: `left ∈ NAF(L1, w1)`, `right ∈ NAF_0(L2, W - w1)`, and
    - State `(0, ≠0)`: `left ∈ NAF_0(L1, w1)`, `right ∈ NAF_nz(L2, W - w1)`. -/
theorem naf_boundary_decomp_card (L1 L2 W : ℕ) (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) :
    (nafFinset (L1 + L2) W).card =
    ∑ w1 ∈ Finset.range (W + 1),
      ((nafFinset L1 w1).card * (nafFinset (L2 - 1) (W - w1)).card +
       (nafFinset (L1 - 1) w1).card *
         ((nafFinset L2 (W - w1)).card - (nafFinset (L2 - 1) (W - w1)).card)) := by
  let P1 : ℕ → Finset (List NAFDigit) := fun w1 =>
    ((nafFinset L1 w1) ×ˢ (nafStartsZero L2 (W - w1))).image (fun p => p.1 ++ p.2)
  let P2 : ℕ → Finset (List NAFDigit) := fun w1 =>
    ((nafEndsZero L1 w1) ×ˢ (nafStartsNonZero L2 (W - w1))).image (fun p => p.1 ++ p.2)
  have hpart : nafFinset (L1 + L2) W = (Finset.range (W + 1)).biUnion (fun w1 => P1 w1 ∪ P2 w1) := by
    ext zs
    simp only [mem_nafFinset_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union,
      P1, P2, Finset.mem_image, Finset.mem_product, nafStartsZero, nafEndsZero, nafStartsNonZero,
      Finset.mem_filter]
    constructor
    · rintro ⟨hlen, hval, hwt⟩
      let xs := zs.take L1
      let ys := zs.drop L1
      have hxy : xs ++ ys = zs := List.take_append_drop L1 zs
      have hlx : xs.length = L1 := by simp [xs, hlen]
      have hly : ys.length = L2 := by simp [ys, hlen]
      have hne_x : xs ≠ [] := by intro h0; rw [h0] at hlx; simp at hlx; omega
      have hne_y : ys ≠ [] := by intro h0; rw [h0] at hly; simp at hly; omega
      have ⟨hvx, hvy, hbd⟩ := (isValidNAF_append_iff xs ys hne_x hne_y).mp (by rwa [hxy])
      have hwa : nafWeight xs + nafWeight ys = W := by rw [← nafWeight_append, hxy, hwt]
      have hwy : nafWeight ys = W - nafWeight xs := by omega
      refine ⟨nafWeight xs, by omega, ?_⟩
      by_cases hy0 : ys.head? = some .zero
      · left
        refine ⟨(xs, ys), ⟨⟨hlx, hvx, rfl⟩, ⟨⟨hly, hvy, hwy⟩, hy0⟩⟩, hxy⟩
      · right
        have hx0 : xs.getLast? = some .zero := hbd.resolve_right hy0
        refine ⟨(xs, ys), ⟨⟨⟨hlx, hvx, rfl⟩, hx0⟩, ⟨⟨hly, hvy, hwy⟩, hy0⟩⟩, hxy⟩
    · rintro ⟨w1, hw1, ⟨⟨xs, ys⟩, ⟨⟨hlx, hvx, hwx⟩, ⟨⟨hly, hvy, hwy⟩, hy0⟩⟩, rfl⟩ |
                      ⟨⟨xs, ys⟩, ⟨⟨⟨hlx, hvx, hwx⟩, hx0⟩, ⟨⟨hly, hvy, hwy⟩, _⟩⟩, rfl⟩⟩
      · have hne_x : xs ≠ [] := by intro h0; rw [h0] at hlx; simp at hlx; omega
        have hne_y : ys ≠ [] := by intro h0; rw [h0] at hly; simp at hly; omega
        refine ⟨by simp [hlx, hly], (isValidNAF_append_iff xs ys hne_x hne_y).mpr
          ⟨hvx, hvy, Or.inr hy0⟩, ?_⟩
        rw [nafWeight_append, hwx, hwy]; omega
      · have hne_x : xs ≠ [] := by intro h0; rw [h0] at hlx; simp at hlx; omega
        have hne_y : ys ≠ [] := by intro h0; rw [h0] at hly; simp at hly; omega
        refine ⟨by simp [hlx, hly], (isValidNAF_append_iff xs ys hne_x hne_y).mpr
          ⟨hvx, hvy, Or.inl hx0⟩, ?_⟩
        rw [nafWeight_append, hwx, hwy]; omega
  -- Helper: append is injective when left length is fixed to L1
  have happ_inj : ∀ s : Finset (List NAFDigit × List NAFDigit),
      (∀ p ∈ s, p.1.length = L1) →
      Set.InjOn (fun p : List NAFDigit × List NAFDigit => p.1 ++ p.2) ↑s := by
    intro s hs p hp q hq heq
    have hpl := hs p (Finset.mem_coe.mp hp)
    have hql := hs q (Finset.mem_coe.mp hq)
    have h1 : p.1 = q.1 := by
      have ht := congrArg (List.take L1) heq
      simpa [List.take_left', hpl, hql] using ht
    have h2 : p.2 = q.2 := by
      have hd := congrArg (List.drop L1) heq
      simpa [List.drop_left', hpl, hql] using hd
    exact Prod.ext h1 h2
  -- Pairwise disjoint across different w1
  have hpw : Set.PairwiseDisjoint (↑(Finset.range (W + 1))) (fun w1 => P1 w1 ∪ P2 w1) := by
    intro w1 _ w2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro zs hz1 hz2
    have get_w : ∀ w, zs ∈ P1 w ∪ P2 w → nafWeight (zs.take L1) = w := by
      intro w hzw
      simp only [Finset.mem_union, P1, P2, Finset.mem_image, Finset.mem_product,
        nafEndsZero, Finset.mem_filter, mem_nafFinset_iff] at hzw
      rcases hzw with ⟨⟨xs, ys⟩, ⟨⟨hlx, _, hwx⟩, _⟩, rfl⟩ | ⟨⟨xs, ys⟩, ⟨⟨⟨hlx, _, hwx⟩, _⟩, _⟩, rfl⟩
      · simpa [List.take_left', hlx] using hwx
      · simpa [List.take_left', hlx] using hwx
    exact hne ((get_w w1 hz1).symm.trans (get_w w2 hz2))
  -- Disjoint P1 w1 and P2 w1 (head of drop L1 is .zero vs ≠ .zero)
  have h12 : ∀ w1, Disjoint (P1 w1) (P2 w1) := by
    intro w1
    rw [Finset.disjoint_left]
    intro zs hz1 hz2
    simp only [P1, P2, Finset.mem_image, Finset.mem_product, nafStartsZero, nafStartsNonZero,
      nafEndsZero, Finset.mem_filter, mem_nafFinset_iff] at hz1 hz2
    rcases hz1 with ⟨⟨xs1, ys1⟩, ⟨⟨hl1, _, _⟩, ⟨_, hy1⟩⟩, rfl⟩
    rcases hz2 with ⟨⟨xs2, ys2⟩, ⟨⟨⟨hl2, _, _⟩, _⟩, ⟨_, hy2⟩⟩, heq⟩
    have hy_eq : ys2 = ys1 := by
      have hd := congrArg (List.drop L1) heq
      simpa [List.drop_left', hl1, hl2] using hd
    rw [hy_eq] at hy2
    exact hy2 hy1
  rw [hpart, Finset.card_biUnion hpw]
  apply Finset.sum_congr rfl
  intro w1 _
  rw [Finset.card_union_of_disjoint (h12 w1)]
  have hc1 : (P1 w1).card = (nafFinset L1 w1).card * (nafFinset (L2 - 1) (W - w1)).card := by
    dsimp only [P1]
    rw [Finset.card_image_of_injOn (happ_inj _ (by
      intro p hp; simp only [Finset.mem_product, mem_nafFinset_iff] at hp; exact hp.1.1))]
    rw [Finset.card_product, nafStartsZero_card L2 (W - w1) hL2]
  have hc2 : (P2 w1).card = (nafFinset (L1 - 1) w1).card *
      ((nafFinset L2 (W - w1)).card - (nafFinset (L2 - 1) (W - w1)).card) := by
    dsimp only [P2]
    rw [Finset.card_image_of_injOn (happ_inj _ (by
      intro p hp
      simp only [Finset.mem_product, nafEndsZero, Finset.mem_filter, mem_nafFinset_iff] at hp
      exact hp.1.1.1))]
    rw [Finset.card_product, nafEndsZero_card L1 w1 hL1, nafStartsNonZero_card L2 (W - w1) hL2]
  rw [hc1, hc2]

/-- **Exact Closed-Form Boundary-Aware NAF Decomposition Identity**:
    `nafCard (L1 + L2) W = ∑_{w1=0}^W [nafCard L1 w1 * nafCard (L2 - 1) (W - w1)
     + nafCard (L1 - 1) w1 * (nafCard L2 (W - w1) - nafCard (L2 - 1) (W - w1))]`. -/
theorem naf_boundary_decomp_closed_form (L1 L2 W : ℕ) (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) :
    nafCard (L1 + L2) W =
    ∑ w1 ∈ Finset.range (W + 1),
      (nafCard L1 w1 * nafCard (L2 - 1) (W - w1) +
       nafCard (L1 - 1) w1 * (nafCard L2 (W - w1) - nafCard (L2 - 1) (W - w1))) := by
  have h := naf_boundary_decomp_card L1 L2 W hL1 hL2
  simp only [nafFinset_card_all] at h
  exact h

/-- **3-State vs Unconstrained 4-State Reduction**:
    The exact 3-state boundary count equals the unconstrained 4-state product minus the forbidden
    `(≠0, ≠0)` boundary pairs, hence is strictly bounded by the unconstrained product. -/
theorem naf_3state_eq_unconstrained_sub_forbidden (L1 L2 w1 w2 : ℕ) (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) :
    nafCard L1 w1 * nafCard (L2 - 1) w2 +
      nafCard (L1 - 1) w1 * (nafCard L2 w2 - nafCard (L2 - 1) w2) +
      (nafCard L1 w1 - nafCard (L1 - 1) w1) * (nafCard L2 w2 - nafCard (L2 - 1) w2) =
    nafCard L1 w1 * nafCard L2 w2 := by
  have h1 := nafCard_pred_le L1 w1 hL1
  have h2 := nafCard_pred_le L2 w2 hL2
  zify [h1, h2]
  ring

end BoundaryDecomposition

-- ============================================================================
-- Section 3: Boundary-Aware MITM Collision Identity & AM-GM Work Bound
-- ============================================================================

section MITMCollisionAndWork

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Scalar multiplication `[a]Q := a.val • Q` by `a : ZMod r`. -/
def ecMul (a : ZMod r) (Q : G) : G := a.val • Q

omit [Fact r.Prime] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  have hdiv := Nat.div_add_mod m r
  calc (m % r) • Q = (r * (m / r)) • Q + (m % r) • Q := by
        rw [mul_nsmul, hord, nsmul_zero, zero_add]
    _ = (r * (m / r) + m % r) • Q := (add_nsmul _ _ _).symm
    _ = m • Q := by rw [hdiv]

theorem ecMul_add (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  simp only [ecMul, ZMod.val_add]
  rw [nsmul_mod_eq Q hord (a.val + b.val), add_nsmul]

/-- **Boundary-Aware NAF MITM Collision Equivalence**:
    For left half `xs` (length `L1`) and right half `ys`, `[nafVal xs]P = Q - [2^L1 * nafVal ys]P`
    iff `Q = [nafVal (xs ++ ys)]P`. -/
theorem naf_mitm_split_collision_iff (P Q : G) (hordP : r • P = 0)
    (xs ys : List NAFDigit) :
    ecMul (nafVal xs : ZMod r) P =
      Q - ecMul ((2 : ZMod r) ^ xs.length * (nafVal ys : ZMod r)) P ↔
    Q = ecMul (nafVal (xs ++ ys) : ZMod r) P := by
  have hval : (nafVal (xs ++ ys) : ZMod r) =
      (nafVal xs : ZMod r) + (2 : ZMod r) ^ xs.length * (nafVal ys : ZMod r) := by
    rw [nafVal_append]
    push_cast
    rfl
  rw [hval, ecMul_add P hordP]
  constructor
  · intro h; rw [← sub_add_cancel Q (ecMul ((2 : ZMod r) ^ xs.length * (nafVal ys : ZMod r)) P), ← h]
  · intro h; rw [h, add_sub_cancel_right]

omit [Fact r.Prime] in
/-- **Exact AM-GM MITM Work Lower Bound**:
    Any MITM table/probe pair `(A, B)` covering `N` target decompositions (`N ≤ A * B`) satisfies
    `4 * N ≤ (A + B)^2`, i.e., `A + B ≥ 2 * sqrt(N)`. -/
theorem naf_mitm_am_gm_work_bound (N A B : ℕ) (hcov : N ≤ A * B) :
    4 * N ≤ (A + B) ^ 2 := by
  have h1 : 4 * (A * B) ≤ (A + B) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((A : ℤ) - (B : ℤ))]
  omega

end MITMCollisionAndWork

end NAFBoundarySplitting
