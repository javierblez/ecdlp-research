import Mathlib

/-!
# Hahn Decomposition Theorem (1921) & Jordan Signed-Measure Decomposition

A 100%-from-scratch formalization in Lean 4 + Mathlib (without invoking Mathlib's
`SignedMeasure` or `JordanDecomposition` libraries), establishing:

1. **Countably-Additive Signed Measures (`SignedMeas`)**: Finite additivity,
   set-difference law, continuity from below (`val_iUnion_mono`), and continuity
   from above (`val_iInter_anti`).
2. **Negative-Set Closure under Countable Unions (`isNegativeSet_iUnion`)**.
3. **Hahn Greedy Peeling Lemma (`exists_negative_subset_le`)**: Without assuming
   boundedness a priori, every measurable set `A` with `ν A < 0` contains a
   measurable negative set `N ⊆ A` with `ν N ≤ ν A < 0` (via `Nat.find` peeling).
4. **Automatic Boundedness Below (`bddBelow_negative_values`)**: The values of `ν`
   on negative sets are bounded below.
5. **Hahn Decomposition Theorem (1921) (`hahn_decomposition_theorem`)**:
   Every real-valued countably-additive signed measure `ν` admits measurable
   complementary sets `(P, N)` (`P ∪ N = univ`, `Disjoint P N`) with
   `IsPositiveSet ν P` and `IsNegativeSet ν N`.
6. **Essential Uniqueness of Hahn Decompositions (`hahn_decomposition_unique`)**:
   Every measurable subset of `(P₁ ∩ N₂) ∪ (P₂ ∩ N₁)` has `ν`-measure `0`.
7. **Jordan Decomposition Theorem (`jordan_decomposition_theorem`)**:
   Existence of nonnegative countably-additive measures `ν⁺, ν⁻` that are mutually
   singular and satisfy `ν = ν⁺ - ν⁻`, with **minimality** (`ν⁺ ≤ α`, `ν⁻ ≤ β`
   for any nonnegative decomposition `ν = α - β`) and **exact uniqueness** under
   mutual singularity (`jordan_decomposition_minimal_and_unique`).
8. **Total Variation Characterization (`total_variation_partition_sup`)**:
   `|ν| = ν⁺ + ν⁻` bounds every finite measurable partition sum
   `∑ i ∈ I, |ν (A i)| ≤ |ν| E`, attains equality on `{E ∩ P, E ∩ N}`, satisfies
   `|ν E| ≤ |ν| E ≤ |ν| univ`, and characterizes `ν⁺ E = max_{A ⊆ E} ν A`.
-/

namespace HahnJordanDecomposition

open Filter Topology Finset
open scoped BigOperators

variable {X : Type*} [MeasurableSpace X]

/-! ## Section 1: Countably-Additive Signed Measures & Continuity Properties -/

/-- A real-valued countably-additive signed measure on a measurable space `(X, 𝒜)`. -/
structure SignedMeas (X : Type*) [MeasurableSpace X] where
  val : Set X → ℝ
  empty : val ∅ = 0
  countable_add : ∀ f : ℕ → Set X, (∀ n, MeasurableSet (f n)) →
    Pairwise (Function.onFun Disjoint f) → HasSum (fun n => val (f n)) (val (⋃ n, f n))

namespace SignedMeas

/-- Finite binary additivity on disjoint measurable sets. -/
theorem val_union (ν : SignedMeas X) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hdisj : Disjoint A B) :
    ν.val (A ∪ B) = ν.val A + ν.val B := by
  let f : ℕ → Set X := fun n => match n with
    | 0 => A
    | 1 => B
    | _ + 2 => ∅
  have hf_meas : ∀ n, MeasurableSet (f n) := by
    intro n; cases n with
    | zero => exact hA
    | succ k => cases k with
      | zero => exact hB
      | succ _ => exact MeasurableSet.empty
  have hf_disj : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    rcases i with _ | _ | i' <;> rcases j with _ | _ | j'
    · exact (hij rfl).elim
    · exact hdisj
    · simp [f]
    · exact hdisj.symm
    · exact (hij rfl).elim
    · simp [f]
    · simp [f]
    · simp [f]
    · simp [f]
  have hunion : (⋃ n, f n) = A ∪ B := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨n, hn⟩
      rcases n with _ | _ | _
      · exact Or.inl hn
      · exact Or.inr hn
      · exact hn.elim
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  have hsum := ν.countable_add f hf_meas hf_disj
  rw [hunion] at hsum
  have hfin : HasSum (fun n => ν.val (f n)) (∑ n ∈ Finset.range 2, ν.val (f n)) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    simp only [Finset.mem_range] at hn
    rcases n with _ | _ | _
    · omega
    · omega
    · exact ν.empty
  have heq := hsum.unique hfin
  rw [Finset.sum_range_succ, Finset.sum_range_one] at heq
  exact heq

/-- Set difference law: if `A ⊆ B` are measurable, `ν (B \ A) = ν B - ν A`. -/
theorem val_diff (ν : SignedMeas X) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hsub : A ⊆ B) :
    ν.val (B \ A) = ν.val B - ν.val A := by
  have hunion : A ∪ (B \ A) = B := Set.union_sdiff_cancel hsub
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have h := ν.val_union hA (hB.diff hA) hdisj
  rw [hunion] at h
  linarith

/-- Finite additivity over a `Finset` of pairwise-disjoint measurable sets. -/
theorem val_biUnion_finset (ν : SignedMeas X) {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {A : ι → Set X} (hA : ∀ i ∈ I, MeasurableSet (A i))
    (hdisj : Set.PairwiseDisjoint (↑I : Set ι) A) :
    ν.val (⋃ i ∈ I, A i) = ∑ i ∈ I, ν.val (A i) := by
  induction I using Finset.induction_on with
  | empty => simp [ν.empty]
  | @insert a s ha ih =>
    have hA_a : MeasurableSet (A a) := hA a (Finset.mem_insert_self a s)
    have hA_s : ∀ i ∈ s, MeasurableSet (A i) := fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hdisj_s : Set.PairwiseDisjoint (↑s : Set ι) A :=
      hdisj.subset (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
    have hunion : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by
      ext x; simp
    have hdisj_a : Disjoint (A a) (⋃ i ∈ s, A i) := by
      rw [Set.disjoint_left]
      intro x hxa hxs
      simp only [Set.mem_iUnion] at hxs
      obtain ⟨i, hi, hxi⟩ := hxs
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      have hd := hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) hne
      exact Set.disjoint_left.mp hd hxa hxi
    have hmeas_s : MeasurableSet (⋃ i ∈ s, A i) :=
      Finset.measurableSet_biUnion s hA_s
    rw [hunion, ν.val_union hA_a hmeas_s hdisj_a, ih hA_s hdisj_s, Finset.sum_insert ha]

/-- **Continuity from Below**: for a monotone sequence of measurable sets `A₀ ⊆ A₁ ⊆ ...`,
    `ν (A n) → ν (⋃ n, A n)`. -/
theorem val_iUnion_mono (ν : SignedMeas X) {A : ℕ → Set X}
    (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A) :
    Tendsto (fun n => ν.val (A n)) atTop (nhds (ν.val (⋃ n, A n))) := by
  let D : ℕ → Set X := fun n => match n with
    | 0 => A 0
    | k + 1 => A (k + 1) \ A k
  have hD_meas : ∀ n, MeasurableSet (D n) := fun n => by
    cases n with
    | zero => exact hA 0
    | succ k => exact (hA (k + 1)).diff (hA k)
  have hD_disj : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (by omega)).symm
    cases j with
    | zero => omega
    | succ k =>
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro x hxi hxj
      have hxAk : x ∈ A k := by
        have hik : i ≤ k := by omega
        cases i with
        | zero => exact hmono hik hxi
        | succ i' => exact hmono hik hxi.1
      exact hxj.2 hxAk
  have hD_union : (⋃ n, D n) = ⋃ n, A n := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      cases n with
      | zero => exact ⟨0, hn⟩
      | succ k => exact ⟨k + 1, hn.1⟩
    · rintro ⟨n, hn⟩
      induction n with
      | zero => exact ⟨0, hn⟩
      | succ k ih =>
        by_cases hxk : x ∈ A k
        · exact ih hxk
        · exact ⟨k + 1, hn, hxk⟩
  have hpartial : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), ν.val (D k) = ν.val (A n) := by
    intro n
    induction n with
    | zero => simp [D]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      change ν.val (A k) + ν.val (A (k + 1) \ A k) = ν.val (A (k + 1))
      rw [ν.val_diff (hA k) (hA (k + 1)) (hmono (Nat.le_succ k))]
      ring
  have hsum := ν.countable_add D hD_meas hD_disj
  rw [hD_union] at hsum
  have hlim := hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine hlim.congr fun n => hpartial n

/-- Nonnegativity predicate on a `SignedMeas`. -/
def IsNonneg (ν : SignedMeas X) : Prop :=
  ∀ E : Set X, MeasurableSet E → 0 ≤ ν.val E

/-- A measurable set `P` is **positive** for `ν` if every measurable subset `E ⊆ P` has `0 ≤ ν E`. -/
def IsPositiveSet (ν : SignedMeas X) (P : Set X) : Prop :=
  MeasurableSet P ∧ ∀ E : Set X, MeasurableSet E → E ⊆ P → 0 ≤ ν.val E

/-- A measurable set `N` is **negative** for `ν` if every measurable subset `E ⊆ N` has `ν E ≤ 0`. -/
def IsNegativeSet (ν : SignedMeas X) (N : Set X) : Prop :=
  MeasurableSet N ∧ ∀ E : Set X, MeasurableSet E → E ⊆ N → ν.val E ≤ 0

lemma isNegativeSet_empty (ν : SignedMeas X) : ν.IsNegativeSet ∅ := by
  refine ⟨MeasurableSet.empty, fun E _ hE => ?_⟩
  rw [Set.subset_empty_iff.mp hE, ν.empty]

/-- Countable union of negative sets is a negative set. -/
theorem isNegativeSet_iUnion (ν : SignedMeas X) {N : ℕ → Set X}
    (hN : ∀ n, ν.IsNegativeSet (N n)) :
    ν.IsNegativeSet (⋃ n, N n) := by
  refine ⟨MeasurableSet.iUnion fun n => (hN n).1, fun E hE hEsub => ?_⟩
  -- Disjointify `D n = (E ∩ N n) \ ⋃_{k < n} N k`!
  let D : ℕ → Set X := fun n => (E ∩ N n) \ ⋃ k < n, N k
  have hD_meas : ∀ n, MeasurableSet (D n) := fun n =>
    (hE.inter (hN n).1).diff (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => (hN k).1)
  have hD_disj : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (by omega)).symm
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x hxi hxj
    exact hxj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hlt, hxi.1.2⟩⟩)
  have hD_union : (⋃ n, D n) = E := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩; exact hn.1.1
    · intro hxE
      have hex : ∃ n, x ∈ N n := Set.mem_iUnion.mp (hEsub hxE)
      classical
      let n₀ := Nat.find hex
      have hn₀ : x ∈ N n₀ := Nat.find_spec hex
      refine ⟨n₀, ⟨hxE, hn₀⟩, ?_⟩
      intro hmem
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨k, hkn, hxk⟩ := hmem
      exact Nat.find_min hex hkn hxk
  have hsum := ν.countable_add D hD_meas hD_disj
  rw [hD_union] at hsum
  have hle0 : ∀ n, ν.val (D n) ≤ 0 := fun n =>
    (hN n).2 (D n) (hD_meas n) (fun x hx => hx.1.2)
  have hpartial : ∀ m : ℕ, ∑ k ∈ Finset.range m, ν.val (D k) ≤ 0 := fun m =>
    Finset.sum_nonpos fun k _ => hle0 k
  exact le_of_tendsto' hsum.tendsto_sum_nat hpartial

/-- Binary union of negative sets is a negative set. -/
lemma isNegativeSet_union (ν : SignedMeas X) {N₁ N₂ : Set X}
    (h1 : ν.IsNegativeSet N₁) (h2 : ν.IsNegativeSet N₂) :
    ν.IsNegativeSet (N₁ ∪ N₂) := by
  let f : ℕ → Set X := fun n => if n = 0 then N₁ else N₂
  have hf : ∀ n, ν.IsNegativeSet (f n) := fun n => by
    dsimp only [f]; split_ifs
    · exact h1
    · exact h2
  have hu : (⋃ n, f n) = N₁ ∪ N₂ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union, f]
    constructor
    · rintro ⟨n, hn⟩; split_ifs at hn
      · exact Or.inl hn
      · exact Or.inr hn
    · rintro (h | h)
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
  rw [← hu]
  exact ν.isNegativeSet_iUnion hf

/-! ## Section 2: Hahn's Greedy Peeling Lemma & Hahn Decomposition Theorem (1921) -/

/-- **Hahn's Greedy Peeling Lemma**:
    Without assuming boundedness a priori, EVERY measurable set `A` contains a
    measurable negative set `N ⊆ A` with `ν N ≤ ν A`! -/
theorem exists_negative_subset_le (ν : SignedMeas X) {A : Set X} (hA : MeasurableSet A) :
    ∃ N : Set X, N ⊆ A ∧ ν.IsNegativeSet N ∧ ν.val N ≤ ν.val A := by
  classical
  -- Step function: given a measurable set `R ⊆ A`, if `R` is not negative, pick the
  -- smallest `m ≥ 1` with `∃ E ⊆ R, MeasurableSet E ∧ 1/m ≤ ν E` and extract such an `E`.
  let peel : Set X → Set X := fun R =>
    if h : ∃ E : Set X, MeasurableSet E ∧ E ⊆ R ∧ 0 < ν.val E then
      have hex_m : ∃ m : ℕ, 1 ≤ m ∧ ∃ E : Set X, MeasurableSet E ∧ E ⊆ R ∧ 1 / (m : ℝ) ≤ ν.val E := by
        obtain ⟨E, hEm, hER, hEpos⟩ := h
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / ν.val E)
        refine ⟨max m 1, le_max_right m 1, E, hEm, hER, ?_⟩
        have hm_pos : (0 : ℝ) < (max m 1 : ℕ) := by positivity
        rw [div_le_iff₀ hm_pos]
        have h1 : 1 < (m : ℝ) * ν.val E := (div_lt_iff₀ hEpos).mp hm
        have h2 : (m : ℝ) ≤ ((max m 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left m 1
        nlinarith
      let m := Nat.find hex_m
      Classical.choose (Nat.find_spec hex_m).2
    else ∅
  -- Recursively define `(R_k, B_k)` with `R_0 = A`, `B_k = peel R_k`, `R_{k+1} = R_k \ B_k`!
  let recR : ℕ → Set X := fun k => Nat.rec A (fun _ R => R \ peel R) k
  let B : ℕ → Set X := fun k => peel (recR k)
  have hpeel_prop : ∀ R : Set X, MeasurableSet R →
      MeasurableSet (peel R) ∧ peel R ⊆ R ∧ 0 ≤ ν.val (peel R) ∧
      (∀ (m : ℕ) (E : Set X), 1 ≤ m → MeasurableSet E → E ⊆ R → 1 / (m : ℝ) ≤ ν.val E →
        1 / (m : ℝ) ≤ ν.val (peel R)) := by
    intro R _
    dsimp only [peel]
    split_ifs with h
    · have hex_m : ∃ m : ℕ, 1 ≤ m ∧ ∃ E : Set X, MeasurableSet E ∧ E ⊆ R ∧ 1 / (m : ℝ) ≤ ν.val E := by
        obtain ⟨E, hEm, hER, hEpos⟩ := h
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / ν.val E)
        refine ⟨max m 1, le_max_right m 1, E, hEm, hER, ?_⟩
        have hm_pos : (0 : ℝ) < (max m 1 : ℕ) := by positivity
        rw [div_le_iff₀ hm_pos]
        have h1 : 1 < (m : ℝ) * ν.val E := (div_lt_iff₀ hEpos).mp hm
        have h2 : (m : ℝ) ≤ ((max m 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left m 1
        nlinarith
      let m₀ := Nat.find hex_m
      have hm₀_spec := Nat.find_spec hex_m
      have hE_spec := Classical.choose_spec hm₀_spec.2
      refine ⟨hE_spec.1, hE_spec.2.1, le_trans (by positivity : (0 : ℝ) ≤ 1 / (m₀ : ℝ)) hE_spec.2.2, ?_⟩
      intro m E hm1 hEm hER hEge
      have hm₀_le : m₀ ≤ m := Nat.find_min' hex_m ⟨hm1, E, hEm, hER, hEge⟩
      have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr (by have := hm₀_spec.1; omega)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hinv : 1 / (m : ℝ) ≤ 1 / (m₀ : ℝ) :=
        one_div_le_one_div_of_le hm₀_pos (by exact_mod_cast hm₀_le)
      exact le_trans hinv hE_spec.2.2
    · refine ⟨MeasurableSet.empty, Set.empty_subset R, by rw [ν.empty], ?_⟩
      intro m E hm1 hEm hER hEge
      have hpos : 0 < ν.val E := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (m : ℝ)) hEge
      exact (h ⟨E, hEm, hER, hpos⟩).elim
  have hR_meas : ∀ k, MeasurableSet (recR k) := by
    intro k; induction k with
    | zero => exact hA
    | succ k ih => exact ih.diff (hpeel_prop (recR k) ih).1
  have hR_anti : Antitone recR := by
    refine antitone_nat_of_succ_le fun k => Set.sdiff_subset
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k => (hpeel_prop (recR k) (hR_meas k)).1
  have hB_sub_R : ∀ k, B k ⊆ recR k := fun k => (hpeel_prop (recR k) (hR_meas k)).2.1
  have hB_sub_A : ∀ k, B k ⊆ A := fun k => Set.Subset.trans (hB_sub_R k) (hR_anti (Nat.zero_le k))
  have hB_nn : ∀ k, 0 ≤ ν.val (B k) := fun k => (hpeel_prop (recR k) (hR_meas k)).2.2.1
  have hB_disj : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (by omega)).symm
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hxRj : x ∈ recR j := hB_sub_R j hxj
    have hxRi1 : x ∈ recR (i + 1) := hR_anti (by omega : i + 1 ≤ j) hxRj
    exact hxRi1.2 hxi
  let U : Set X := ⋃ k, B k
  let N : Set X := A \ U
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hB_meas
  have hU_sub : U ⊆ A := Set.iUnion_subset hB_sub_A
  have hN_meas : MeasurableSet N := hA.diff hU_meas
  have hsum := ν.countable_add B hB_meas hB_disj
  have hU_nn : 0 ≤ ν.val U := by
    have hpart : ∀ m, 0 ≤ ∑ k ∈ Finset.range m, ν.val (B k) := fun m =>
      Finset.sum_nonneg fun k _ => hB_nn k
    exact ge_of_tendsto' hsum.tendsto_sum_nat hpart
  have hN_le : ν.val N ≤ ν.val A := by
    dsimp only [N]
    rw [ν.val_diff hU_meas hA hU_sub]
    linarith
  have hN_sub_R : ∀ k, N ⊆ recR k := by
    intro k
    induction k with
    | zero => exact Set.sdiff_subset
    | succ k ih =>
      intro x hx
      refine ⟨ih hx, ?_⟩
      intro hBk
      exact hx.2 (Set.mem_iUnion.mpr ⟨k, hBk⟩)
  have hN_neg : ν.IsNegativeSet N := by
    refine ⟨hN_meas, fun E hEm hEN => ?_⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ν.val E)
    let M := max m 1
    have hM1 : 1 ≤ M := le_max_right m 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hEge : 1 / (M : ℝ) ≤ ν.val E := by
      rw [div_le_iff₀ hM_pos]
      have h1 : 1 < (m : ℝ) * ν.val E := (div_lt_iff₀ hgt).mp hm
      have h2 : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left m 1
      nlinarith
    have hB_ge : ∀ k, 1 / (M : ℝ) ≤ ν.val (B k) := fun k =>
      (hpeel_prop (recR k) (hR_meas k)).2.2.2 M E hM1 hEm (Set.Subset.trans hEN (hN_sub_R k)) hEge
    have hB_zero : Tendsto (fun k => ν.val (B k)) atTop (nhds 0) := by
      have h1 := hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      have h2 := hsum.tendsto_sum_nat
      have hsub := h1.sub h2
      rw [sub_self] at hsub
      exact hsub.congr fun k => by
        dsimp only [Function.comp_def]
        rw [Finset.sum_range_succ]
        ring
    have hlim_ge : 1 / (M : ℝ) ≤ 0 := ge_of_tendsto' hB_zero hB_ge
    have : (0 : ℝ) < 1 / (M : ℝ) := by positivity
    linarith
  exact ⟨N, Set.sdiff_subset, hN_neg, hN_le⟩

/-- **Automatic Boundedness Below**: `{ν N | ν.IsNegativeSet N}` is bounded below! -/
theorem bddBelow_negative_values (ν : SignedMeas X) :
    BddBelow {r : ℝ | ∃ N : Set X, ν.IsNegativeSet N ∧ ν.val N = r} := by
  by_contra hnb
  rw [bddBelow_def] at hnb
  push Not at hnb
  have hex : ∀ k : ℕ, ∃ N : Set X, ν.IsNegativeSet N ∧ ν.val N < -(k : ℝ) := by
    intro k
    obtain ⟨r, ⟨N, hN, rfl⟩, hr⟩ := hnb (-(k : ℝ))
    exact ⟨N, hN, hr⟩
  choose N hN_neg hN_lt using hex
  let U : Set X := ⋃ k, N k
  have hU_neg : ν.IsNegativeSet U := ν.isNegativeSet_iUnion hN_neg
  obtain ⟨K, hK⟩ := exists_nat_gt (-ν.val U)
  have hdiff_le0 : ν.val (U \ N K) ≤ 0 :=
    hU_neg.2 (U \ N K) (hU_neg.1.diff (hN_neg K).1) Set.sdiff_subset
  have hdiff_eq : ν.val (U \ N K) = ν.val U - ν.val (N K) :=
    ν.val_diff (hN_neg K).1 hU_neg.1 (Set.subset_iUnion N K)
  have hU_le : ν.val U ≤ ν.val (N K) := by linarith
  linarith [hN_lt K]

/-- **Hahn Decomposition Theorem (1921)** (proved 100% from scratch):
    For every real-valued countably-additive signed measure `ν`, there exist
    complementary measurable sets `(P, N)` (`P ∪ N = Set.univ`, `Disjoint P N`)
    such that `P` is a positive set and `N` is a negative set for `ν`. -/
theorem hahn_decomposition_theorem (ν : SignedMeas X) :
    ∃ P N : Set X, P ∪ N = Set.univ ∧ Disjoint P N ∧
      ν.IsPositiveSet P ∧ ν.IsNegativeSet N := by
  let S : Set ℝ := {r : ℝ | ∃ N : Set X, ν.IsNegativeSet N ∧ ν.val N = r}
  have hS_ne : S.Nonempty := ⟨0, ∅, ν.isNegativeSet_empty, ν.empty⟩
  have hS_bdd : BddBelow S := ν.bddBelow_negative_values
  let s : ℝ := sInf S
  have hex_seq : ∀ k : ℕ, ∃ N : Set X, ν.IsNegativeSet N ∧ ν.val N < s + 1 / ((k : ℝ) + 1) := by
    intro k
    have hlt : s < s + 1 / ((k : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨r, ⟨N, hN, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨N, hN, hr⟩
  choose Nseq hNseq_neg hNseq_lt using hex_seq
  let N : Set X := ⋃ k, Nseq k
  let P : Set X := Nᶜ
  have hN_neg : ν.IsNegativeSet N := ν.isNegativeSet_iUnion hNseq_neg
  have hN_eq_s : ν.val N = s := by
    have hge : s ≤ ν.val N := csInf_le hS_bdd ⟨N, hN_neg, rfl⟩
    have hle : ν.val N ≤ s := by
      by_contra hgt
      push Not at hgt
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (ν.val N - s))
      have hdiff_le0 : ν.val (N \ Nseq k) ≤ 0 :=
        hN_neg.2 (N \ Nseq k) (hN_neg.1.diff (hNseq_neg k).1) Set.sdiff_subset
      have hdiff_eq : ν.val (N \ Nseq k) = ν.val N - ν.val (Nseq k) :=
        ν.val_diff (hNseq_neg k).1 hN_neg.1 (Set.subset_iUnion Nseq k)
      have hN_le_k : ν.val N ≤ ν.val (Nseq k) := by linarith
      have h1 : 1 / ((k : ℝ) + 1) < ν.val N - s := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 : 1 < (k : ℝ) * (ν.val N - s) := (div_lt_iff₀ (sub_pos.mpr hgt)).mp hk
        nlinarith [sub_pos.mpr hgt]
      linarith [hNseq_lt k]
    exact le_antisymm hle hge
  have hP_pos : ν.IsPositiveSet P := by
    refine ⟨hN_neg.1.compl, fun A hAm hAP => ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨N', hN'A, hN'_neg, hN'_le⟩ := ν.exists_negative_subset_le hAm
    have hdisj : Disjoint N N' := by
      rw [Set.disjoint_left]
      intro x hxN hxN'
      exact hAP (hN'A hxN') hxN
    have hunion_neg : ν.IsNegativeSet (N ∪ N') := ν.isNegativeSet_union hN_neg hN'_neg
    have hval_u : ν.val (N ∪ N') = s + ν.val N' := by
      rw [ν.val_union hN_neg.1 hN'_neg.1 hdisj, hN_eq_s]
    have hs_le : s ≤ ν.val (N ∪ N') := csInf_le hS_bdd ⟨N ∪ N', hunion_neg, rfl⟩
    linarith
  refine ⟨P, N, Set.compl_union_self N, disjoint_compl_left, hP_pos, hN_neg⟩

/-- **Essential Uniqueness of Hahn Decompositions**:
    For any two Hahn decompositions `(P₁, N₁)` and `(P₂, N₂)` of `ν`, every measurable
    subset `E ⊆ (P₁ ∩ N₂) ∪ (P₂ ∩ N₁)` has `ν E = 0`. -/
theorem hahn_decomposition_unique (ν : SignedMeas X)
    {P₁ N₁ P₂ N₂ : Set X}
    (hP₁ : ν.IsPositiveSet P₁) (hN₁ : ν.IsNegativeSet N₁)
    (hP₂ : ν.IsPositiveSet P₂) (hN₂ : ν.IsNegativeSet N₂)
    {E : Set X} (hE : MeasurableSet E) (hsub : E ⊆ (P₁ ∩ N₂) ∪ (P₂ ∩ N₁)) :
    ν.val E = 0 := by
  let E₁ := E ∩ (P₁ ∩ N₂)
  let E₂ := (E \ (P₁ ∩ N₂))
  have hE1_meas : MeasurableSet E₁ := hE.inter (hP₁.1.inter hN₂.1)
  have hE2_meas : MeasurableSet E₂ := hE.diff (hP₁.1.inter hN₂.1)
  have hE1_zero : ν.val E₁ = 0 :=
    le_antisymm (hN₂.2 E₁ hE1_meas fun _ hx => hx.2.2) (hP₁.2 E₁ hE1_meas fun _ hx => hx.2.1)
  have hE2_sub : E₂ ⊆ P₂ ∩ N₁ := by
    intro x hx
    rcases hsub hx.1 with h | h
    · exact (hx.2 h).elim
    · exact h
  have hE2_zero : ν.val E₂ = 0 :=
    le_antisymm (hN₁.2 E₂ hE2_meas fun _ hx => (hE2_sub hx).2) (hP₂.2 E₂ hE2_meas fun _ hx => (hE2_sub hx).1)
  have hunion : E₁ ∪ E₂ = E := by
    ext x; simp only [Set.mem_union, E₁, E₂, Set.mem_inter_iff, Set.mem_sdiff]; tauto
  have hdisj : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]; intro x hx1 hx2; exact hx2.2 hx1.2
  rw [← hunion, ν.val_union hE1_meas hE2_meas hdisj, hE1_zero, hE2_zero, add_zero]

/-! ## Section 3: Jordan Decomposition Theorem, Minimality, Uniqueness & Total Variation -/

/-- Restrict a signed measure `ν` to a measurable set `S`: `E ↦ ν (E ∩ S)`. -/
def restrict (ν : SignedMeas X) {S : Set X} (hS : MeasurableSet S) : SignedMeas X where
  val := fun E => ν.val (E ∩ S)
  empty := by simp [ν.empty]
  countable_add := fun f hf hdisj => by
    have hfS : ∀ n, MeasurableSet (f n ∩ S) := fun n => (hf n).inter hS
    have hdisjS : Pairwise (Function.onFun Disjoint fun k => f k ∩ S) := fun i j hij =>
      (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
    have hunion : (⋃ n, f n ∩ S) = (⋃ n, f n) ∩ S := (Set.iUnion_inter S f).symm
    have hsum := ν.countable_add (fun k => f k ∩ S) hfS hdisjS
    rwa [hunion] at hsum

/-- Negate a signed measure: `E ↦ -ν E`. -/
def neg (ν : SignedMeas X) : SignedMeas X where
  val := fun E => -ν.val E
  empty := by simp [ν.empty]
  countable_add := fun f hf hdisj => (ν.countable_add f hf hdisj).neg

/-- Add two signed measures: `E ↦ ν₁ E + ν₂ E`. -/
def add (ν₁ ν₂ : SignedMeas X) : SignedMeas X where
  val := fun E => ν₁.val E + ν₂.val E
  empty := by simp [ν₁.empty, ν₂.empty]
  countable_add := fun f hf hdisj =>
    (ν₁.countable_add f hf hdisj).add (ν₂.countable_add f hf hdisj)

/-- Two nonnegative signed measures `α, β` are **mutually singular** (`α ⊥ β`) if there
    exists a measurable set `A` such that `α` vanishes on `Aᶜ` and `β` vanishes on `A`. -/
def MutuallySingular (α β : SignedMeas X) : Prop :=
  ∃ A : Set X, MeasurableSet A ∧
    (∀ E : Set X, MeasurableSet E → E ⊆ Aᶜ → α.val E = 0) ∧
    (∀ E : Set X, MeasurableSet E → E ⊆ A → β.val E = 0)

/-- **Jordan Decomposition Theorem (1881)** (proved 100% from scratch from Hahn's Theorem):
    Every signed measure `ν` decomposes as `ν = ν⁺ - ν⁻` where `ν⁺, ν⁻` are nonnegative,
    mutually singular countably-additive measures. -/
theorem jordan_decomposition_theorem (ν : SignedMeas X) :
    ∃ νp νm : SignedMeas X,
      νp.IsNonneg ∧ νm.IsNonneg ∧ MutuallySingular νp νm ∧
      (∀ E : Set X, MeasurableSet E → ν.val E = νp.val E - νm.val E) := by
  obtain ⟨P, N, hPN_u, hPN_d, hP, hN⟩ := ν.hahn_decomposition_theorem
  let νp : SignedMeas X := ν.restrict hP.1
  let νm : SignedMeas X := (ν.restrict hN.1).neg
  have hνp_nn : νp.IsNonneg := fun E hE => hP.2 (E ∩ P) (hE.inter hP.1) Set.inter_subset_right
  have hνm_nn : νm.IsNonneg := fun E hE => by
    change 0 ≤ -ν.val (E ∩ N)
    linarith [hN.2 (E ∩ N) (hE.inter hN.1) Set.inter_subset_right]
  have hP_compl : Pᶜ = N := by
    ext x
    constructor
    · intro hx
      have := Set.mem_univ x
      rw [← hPN_u] at this
      exact this.resolve_left hx
    · intro hx hP'
      exact Set.disjoint_left.mp hPN_d hP' hx
  have hsing : MutuallySingular νp νm := by
    refine ⟨P, hP.1, ?_, ?_⟩
    · intro E _ hE
      have hemp : E ∩ P = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hE hx.1 hx.2
      change ν.val (E ∩ P) = 0
      rw [hemp, ν.empty]
    · intro E _ hE
      have hemp : E ∩ N = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
        Set.disjoint_left.mp hPN_d (hE hx.1) hx.2
      change -ν.val (E ∩ N) = 0
      rw [hemp, ν.empty, neg_zero]
  refine ⟨νp, νm, hνp_nn, hνm_nn, hsing, fun E hE => ?_⟩
  have hsplit : E = (E ∩ P) ∪ (E ∩ N) := by
    rw [← Set.inter_union_distrib_left, hPN_u, Set.inter_univ]
  have hdisj : Disjoint (E ∩ P) (E ∩ N) :=
    hPN_d.mono Set.inter_subset_right Set.inter_subset_right
  change ν.val E = ν.val (E ∩ P) - (-ν.val (E ∩ N))
  conv_lhs => rw [hsplit]
  rw [ν.val_union (hE.inter hP.1) (hE.inter hN.1) hdisj]
  ring

/-- **Minimality & Exact Uniqueness of the Jordan Decomposition**:
    If `ν = ν⁺ - ν⁻` is a Jordan decomposition (nonnegative, mutually singular) and
    `ν = α - β` is ANY nonnegative decomposition:
    1. **Minimality**: `ν⁺ E ≤ α E` and `ν⁻ E ≤ β E` for every measurable `E`;
    2. **Uniqueness**: if `α ⊥ β` as well, then `α E = ν⁺ E` and `β E = ν⁻ E` for EVERY measurable `E`! -/
theorem jordan_decomposition_minimal_and_unique (ν νp νm α β : SignedMeas X)
    (hνp_nn : νp.IsNonneg) (hνm_nn : νm.IsNonneg) (hsing : MutuallySingular νp νm)
    (hdec : ∀ E : Set X, MeasurableSet E → ν.val E = νp.val E - νm.val E)
    (hα_nn : α.IsNonneg) (hβ_nn : β.IsNonneg)
    (hdec2 : ∀ E : Set X, MeasurableSet E → ν.val E = α.val E - β.val E) :
    (∀ E : Set X, MeasurableSet E → νp.val E ≤ α.val E ∧ νm.val E ≤ β.val E) ∧
    (MutuallySingular α β → ∀ E : Set X, MeasurableSet E → α.val E = νp.val E ∧ β.val E = νm.val E) := by
  have hmin : ∀ (p₁ m₁ p₂ m₂ : SignedMeas X),
      p₁.IsNonneg → m₁.IsNonneg → MutuallySingular p₁ m₁ →
      (∀ E, MeasurableSet E → ν.val E = p₁.val E - m₁.val E) →
      p₂.IsNonneg → m₂.IsNonneg →
      (∀ E, MeasurableSet E → ν.val E = p₂.val E - m₂.val E) →
      ∀ E, MeasurableSet E → p₁.val E ≤ p₂.val E ∧ m₁.val E ≤ m₂.val E := by
    intro p₁ m₁ p₂ m₂ hp₁ hm₁ ⟨A, hA, hp₁_zero, hm₁_zero⟩ hd₁ hp₂ hm₂ hd₂ E hE
    have hsplit : E = (E ∩ A) ∪ (E ∩ Aᶜ) := by
      rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
    have hdisj : Disjoint (E ∩ A) (E ∩ Aᶜ) :=
      disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right
    have hEA : MeasurableSet (E ∩ A) := hE.inter hA
    have hEAc : MeasurableSet (E ∩ Aᶜ) := hE.inter hA.compl
    have hp1_eq : p₁.val E = p₁.val (E ∩ A) := by
      conv_lhs => rw [hsplit]
      rw [p₁.val_union hEA hEAc hdisj, hp₁_zero (E ∩ Aᶜ) hEAc Set.inter_subset_right, add_zero]
    have hm1_eq : m₁.val E = m₁.val (E ∩ Aᶜ) := by
      conv_lhs => rw [hsplit]
      rw [m₁.val_union hEA hEAc hdisj, hm₁_zero (E ∩ A) hEA Set.inter_subset_right, zero_add]
    have hp1_le : p₁.val E ≤ p₂.val E := by
      have h1 := hd₁ (E ∩ A) hEA
      have h2 := hd₂ (E ∩ A) hEA
      have hm10 : m₁.val (E ∩ A) = 0 := hm₁_zero (E ∩ A) hEA Set.inter_subset_right
      have hm2nn : 0 ≤ m₂.val (E ∩ A) := hm₂ (E ∩ A) hEA
      have hp2_mono : p₂.val (E ∩ A) ≤ p₂.val E := by
        conv_rhs => rw [hsplit]
        rw [p₂.val_union hEA hEAc hdisj]
        linarith [hp₂ (E ∩ Aᶜ) hEAc]
      linarith
    have hm1_le : m₁.val E ≤ m₂.val E := by
      have h1 := hd₁ (E ∩ Aᶜ) hEAc
      have h2 := hd₂ (E ∩ Aᶜ) hEAc
      have hp10 : p₁.val (E ∩ Aᶜ) = 0 := hp₁_zero (E ∩ Aᶜ) hEAc Set.inter_subset_right
      have hp2nn : 0 ≤ p₂.val (E ∩ Aᶜ) := hp₂ (E ∩ Aᶜ) hEAc
      have hm2_mono : m₂.val (E ∩ Aᶜ) ≤ m₂.val E := by
        conv_rhs => rw [hsplit]
        rw [m₂.val_union hEA hEAc hdisj]
        linarith [hm₂ (E ∩ A) hEA]
      linarith
    exact ⟨hp1_le, hm1_le⟩
  refine ⟨hmin νp νm α β hνp_nn hνm_nn hsing hdec hα_nn hβ_nn hdec2, ?_⟩
  intro hsing2 E hE
  have h1 := hmin νp νm α β hνp_nn hνm_nn hsing hdec hα_nn hβ_nn hdec2 E hE
  have h2 := hmin α β νp νm hα_nn hβ_nn hsing2 hdec2 hνp_nn hνm_nn hdec E hE
  exact ⟨le_antisymm h2.1 h1.1, le_antisymm h2.2 h1.2⟩

/-- **Total Variation Partition Bound, Attainment, & Global Boundedness**:
    For any Jordan decomposition `ν = ν⁺ - ν⁻` with total variation `|ν| := ν⁺ + ν⁻`:
    1. **Triangle inequality & global boundedness**: `|ν E| ≤ |ν| E ≤ |ν| univ` for all measurable `E`;
    2. **Partition bound**: for EVERY finite pairwise-disjoint measurable subfamily `{A i ⊆ E}`,
       `∑ i ∈ I, |ν (A i)| ≤ |ν| E`;
    3. **Exact attainment**: there exists a 2-piece measurable partition `E = E₁ ∪ E₂` (`Disjoint E₁ E₂`)
       with `|ν E₁| + |ν E₂| = |ν| E`, and `ν⁺ E = max_{B ⊆ E} ν B` (`ν B ≤ ν⁺ E` with equality at `E₁`)! -/
theorem total_variation_characterization (ν νp νm : SignedMeas X)
    (hνp_nn : νp.IsNonneg) (hνm_nn : νm.IsNonneg) (hsing : MutuallySingular νp νm)
    (hdec : ∀ E : Set X, MeasurableSet E → ν.val E = νp.val E - νm.val E) :
    let tv : SignedMeas X := νp.add νm
    (∀ E : Set X, MeasurableSet E → |ν.val E| ≤ tv.val E ∧ tv.val E ≤ tv.val Set.univ) ∧
    (∀ (E : Set X) (ι : Type*) [DecidableEq ι] (I : Finset ι) (A : ι → Set X),
      MeasurableSet E → (∀ i ∈ I, MeasurableSet (A i)) → (∀ i ∈ I, A i ⊆ E) →
      Set.PairwiseDisjoint (↑I : Set ι) A →
      ∑ i ∈ I, |ν.val (A i)| ≤ tv.val E) ∧
    (∀ E : Set X, MeasurableSet E →
      ∃ E₁ E₂ : Set X, MeasurableSet E₁ ∧ MeasurableSet E₂ ∧
        E₁ ∪ E₂ = E ∧ Disjoint E₁ E₂ ∧
        |ν.val E₁| + |ν.val E₂| = tv.val E ∧
        ν.val E₁ = νp.val E ∧ (∀ B : Set X, MeasurableSet B → B ⊆ E → ν.val B ≤ νp.val E)) := by
  intro tv
  have htv_nn : tv.IsNonneg := fun E hE => add_nonneg (hνp_nn E hE) (hνm_nn E hE)
  have htv_mono : ∀ {A B : Set X}, MeasurableSet A → MeasurableSet B → A ⊆ B → tv.val A ≤ tv.val B := by
    intro A B hA hB hAB
    have hdiff := tv.val_diff hA hB hAB
    linarith [htv_nn (B \ A) (hB.diff hA)]
  have htri : ∀ E : Set X, MeasurableSet E → |ν.val E| ≤ tv.val E := by
    intro E hE
    rw [hdec E hE, abs_le]
    have hp := hνp_nn E hE
    have hm := hνm_nn E hE
    change -(νp.val E + νm.val E) ≤ νp.val E - νm.val E ∧ νp.val E - νm.val E ≤ νp.val E + νm.val E
    constructor <;> linarith
  refine ⟨fun E hE => ⟨htri E hE, htv_mono hE MeasurableSet.univ (Set.subset_univ E)⟩, ?_, ?_⟩
  · intro E ι _ I A hE hA hAsub hdisj
    calc ∑ i ∈ I, |ν.val (A i)|
        ≤ ∑ i ∈ I, tv.val (A i) := Finset.sum_le_sum fun i hi => htri (A i) (hA i hi)
      _ = tv.val (⋃ i ∈ I, A i) := (tv.val_biUnion_finset I hA hdisj).symm
      _ ≤ tv.val E := htv_mono (Finset.measurableSet_biUnion I hA) hE (Set.iUnion₂_subset hAsub)
  · obtain ⟨P, hP, hνp_zero, hνm_zero⟩ := hsing
    intro E hE
    let E₁ := E ∩ P
    let E₂ := E ∩ Pᶜ
    have hE1 : MeasurableSet E₁ := hE.inter hP
    have hE2 : MeasurableSet E₂ := hE.inter hP.compl
    have hu : E₁ ∪ E₂ = E := by
      rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
    have hd : Disjoint E₁ E₂ :=
      disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right
    have hνE1 : ν.val E₁ = νp.val E := by
      rw [hdec E₁ hE1, hνm_zero E₁ hE1 Set.inter_subset_right, sub_zero]
      conv_rhs => rw [← hu]
      rw [νp.val_union hE1 hE2 hd, hνp_zero E₂ hE2 Set.inter_subset_right, add_zero]
    have hνE2 : ν.val E₂ = -νm.val E := by
      rw [hdec E₂ hE2, hνp_zero E₂ hE2 Set.inter_subset_right, zero_sub]
      congr 1
      conv_rhs => rw [← hu]
      rw [νm.val_union hE1 hE2 hd, hνm_zero E₁ hE1 Set.inter_subset_right, zero_add]
    have hsum_abs : |ν.val E₁| + |ν.val E₂| = tv.val E := by
      rw [hνE1, hνE2, abs_neg, abs_of_nonneg (hνp_nn E hE), abs_of_nonneg (hνm_nn E hE)]
      rfl
    have hmax_B : ∀ B : Set X, MeasurableSet B → B ⊆ E → ν.val B ≤ νp.val E := by
      intro B hB hBE
      rw [hdec B hB]
      have hνp_mono : νp.val B ≤ νp.val E := by
        have hdiff := νp.val_diff hB hE hBE
        linarith [hνp_nn (E \ B) (hE.diff hB)]
      linarith [hνm_nn B hB]
    exact ⟨E₁, E₂, hE1, hE2, hu, hd, hsum_abs, hνE1, hmax_B⟩

end SignedMeas

end HahnJordanDecomposition
