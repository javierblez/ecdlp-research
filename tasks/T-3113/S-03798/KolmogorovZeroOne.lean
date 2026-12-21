import Mathlib

/-!
# Dynkin's π-λ Theorem (1959) and Kolmogorov's Zero-One Law (1933)

A 100%-from-scratch Lean 4 + Mathlib formalization of:
1. **Dynkin's π-λ Theorem (1959)**: A self-contained `DynkinSystem` (λ-system) API,
   minimal generated Dynkin system, two-step intersection-closure twist on π-systems,
   and `dynkin_pi_lambda_theorem` proving `generateFrom P ≤ D` whenever `P` is a
   π-system contained in a Dynkin system `D`.
2. **Uniqueness of Probability Measures on π-Systems**: Two probability measures
   agreeing on a π-system `P` agree on the entire generated σ-algebra `generateFrom P`.
3. **Independence Upgrade & Disjoint-Block Independence**: Pairwise independence of
   two π-systems upgrades to full σ-algebra independence (`indep_generateFrom_of_indep_piSystem`),
   and for any mutually independent sequence of sub-σ-algebras `m : ℕ → MeasurableSpace Ω`,
   disjoint index blocks `⨆ i ∈ S, m i` and `⨆ j ∈ T, m j` are independent.
4. **Kolmogorov's Zero-One Law (1933)**: Every tail event `A ∈ ⋂ₙ σ(mₙ, mₙ₊₁, ...)` of a
   mutually independent sequence of sub-σ-algebras satisfies `μ A = 0 ∨ μ A = 1`.
5. **Tail-Measurable Random Variables Are Almost Surely Constant**: Every real-valued
   random variable measurable with respect to the tail σ-algebra is almost surely constant.

Proved directly from measure axioms without invoking Mathlib's `IsPiSystem.induction_on`,
`IndepSets`, `iIndepSets`, or `measure_zero_or_one`.
-/

open MeasureTheory Filter

namespace KolmogorovZeroOne

variable {Ω : Type*}

/-! ## Section 1: Dynkin Systems (λ-Systems) & Dynkin's π-λ Theorem (1959) -/

/-- A collection of subsets `P` is a **π-system** if it is closed under binary intersection. -/
def IsPiSystem' (P : Set (Set Ω)) : Prop :=
  ∀ A ∈ P, ∀ B ∈ P, A ∩ B ∈ P

/-- A **Dynkin system** (λ-system) on `Ω`: contains `univ`, closed under proper set
    differences `B \ A` (`A ⊆ B`), and closed under monotone countable unions. -/
structure DynkinSystem (Ω : Type*) where
  sets : Set (Set Ω)
  univ_mem : Set.univ ∈ sets
  sdiff_mem : ∀ {A B : Set Ω}, A ∈ sets → B ∈ sets → A ⊆ B → B \ A ∈ sets
  iUnion_mono_mem : ∀ {f : ℕ → Set Ω}, (∀ n, f n ∈ sets) → Monotone f → (⋃ n, f n) ∈ sets

namespace DynkinSystem

lemma empty_mem (D : DynkinSystem Ω) : (∅ : Set Ω) ∈ D.sets := by
  have h := D.sdiff_mem D.univ_mem D.univ_mem Set.Subset.rfl
  simpa using h

lemma compl_mem (D : DynkinSystem Ω) {A : Set Ω} (hA : A ∈ D.sets) : Aᶜ ∈ D.sets := by
  have h := D.sdiff_mem hA D.univ_mem (Set.subset_univ A)
  have heq : Set.univ \ A = Aᶜ := by ext x; simp
  rwa [heq] at h

lemma union_disjoint_mem (D : DynkinSystem Ω) {A B : Set Ω}
    (hA : A ∈ D.sets) (hB : B ∈ D.sets) (hdisj : Disjoint A B) : A ∪ B ∈ D.sets := by
  have hsub : A ⊆ Bᶜ := hdisj.subset_compl_right
  have h1 : Bᶜ \ A ∈ D.sets := D.sdiff_mem hA (D.compl_mem hB) hsub
  have h2 : (Bᶜ \ A)ᶜ ∈ D.sets := D.compl_mem h1
  have heq : (Bᶜ \ A)ᶜ = A ∪ B := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_union]
    tauto
  rwa [heq] at h2

/-- A Dynkin system closed under binary intersection is a full σ-algebra (`MeasurableSpace`). -/
@[instance_reducible]
def toMeasurableSpace (D : DynkinSystem Ω)
    (hinter : ∀ {A B : Set Ω}, A ∈ D.sets → B ∈ D.sets → A ∩ B ∈ D.sets) :
    MeasurableSpace Ω where
  MeasurableSet' A := A ∈ D.sets
  measurableSet_empty := D.empty_mem
  measurableSet_compl _ hA := D.compl_mem hA
  measurableSet_iUnion f hf := by
    have hunion_bin : ∀ {A B : Set Ω}, A ∈ D.sets → B ∈ D.sets → A ∪ B ∈ D.sets := by
      intro A B hA hB
      have h := D.compl_mem (hinter (D.compl_mem hA) (D.compl_mem hB))
      have heq : (Aᶜ ∩ Bᶜ)ᶜ = A ∪ B := by
        ext x; simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union]; tauto
      rwa [heq] at h
    let S : ℕ → Set Ω := fun n => ⋃ k ∈ Finset.range n, f k
    have hS_mem : ∀ n, S n ∈ D.sets := by
      intro n
      induction n with
      | zero => simpa [S] using D.empty_mem
      | succ n ih =>
        have heq : S (n + 1) = S n ∪ f n := by
          ext x
          simp only [S, Set.mem_iUnion, Finset.mem_range, Set.mem_union]
          constructor
          · rintro ⟨k, hk, hxk⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · exact Or.inl ⟨k, hlt, hxk⟩
            · exact Or.inr hxk
          · rintro (⟨k, hk, hxk⟩ | hxn)
            · exact ⟨k, Nat.lt_succ_of_lt hk, hxk⟩
            · exact ⟨n, Nat.lt_succ_self n, hxn⟩
        rw [heq]
        exact hunion_bin ih (hf n)
    have hS_mono : Monotone S := by
      intro i j hij x hx
      simp only [S, Set.mem_iUnion, Finset.mem_range] at hx ⊢
      obtain ⟨k, hk, hxk⟩ := hx
      exact ⟨k, lt_of_lt_of_le hk hij, hxk⟩
    have hS_eq : (⋃ n, S n) = ⋃ n, f n := by
      ext x
      simp only [S, Set.mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨_, k, _, hxk⟩; exact ⟨k, hxk⟩
      · rintro ⟨k, hxk⟩; exact ⟨k + 1, k, Nat.lt_succ_self k, hxk⟩
    rw [← hS_eq]
    exact D.iUnion_mono_mem hS_mem hS_mono

/-- The minimal Dynkin system generated by a collection `C` of subsets of `Ω`. -/
def generate (C : Set (Set Ω)) : DynkinSystem Ω where
  sets := {E | ∀ D : DynkinSystem Ω, C ⊆ D.sets → E ∈ D.sets}
  univ_mem D _ := D.univ_mem
  sdiff_mem hA hB hsub D hCD := D.sdiff_mem (hA D hCD) (hB D hCD) hsub
  iUnion_mono_mem hf hmono D hCD := D.iUnion_mono_mem (fun n => hf n D hCD) hmono

lemma subset_generate {C : Set (Set Ω)} : C ⊆ (generate C).sets :=
  fun _ hE _ hCD => hCD hE

lemma generate_le {C : Set (Set Ω)} {D : DynkinSystem Ω} (hCD : C ⊆ D.sets) :
    (generate C).sets ⊆ D.sets :=
  fun _ hE => hE D hCD

/-- Auxiliary twist: for `B ∈ D.sets`, `{A | A ∩ B ∈ D.sets}` is again a Dynkin system. -/
def interRestrict (D : DynkinSystem Ω) {B : Set Ω} (hB : B ∈ D.sets) : DynkinSystem Ω where
  sets := {A | A ∩ B ∈ D.sets}
  univ_mem := by simpa using hB
  sdiff_mem := by
    intro A A' hA hA' hsub
    have heq : (A' \ A) ∩ B = (A' ∩ B) \ (A ∩ B) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
    change (A' \ A) ∩ B ∈ D.sets
    rw [heq]
    exact D.sdiff_mem hA hA' (Set.inter_subset_inter_left B hsub)
  iUnion_mono_mem := by
    intro f hf hmono
    change (⋃ n, f n) ∩ B ∈ D.sets
    rw [Set.iUnion_inter]
    exact D.iUnion_mono_mem hf (fun _ _ hij => Set.inter_subset_inter_left B (hmono hij))

/-- Key two-step Dynkin twist: the Dynkin system generated by a π-system `P`
    is closed under binary intersection. -/
theorem generate_inter_closed {P : Set (Set Ω)} (hP : IsPiSystem' P) :
    ∀ {A B : Set Ω}, A ∈ (generate P).sets → B ∈ (generate P).sets → A ∩ B ∈ (generate P).sets := by
  let L := generate P
  -- Step 1: Every `B ∈ P` intersects every `A ∈ L` inside `L`.
  have hstep1 : ∀ B ∈ P, ∀ A ∈ L.sets, A ∩ B ∈ L.sets := by
    intro B hB
    let D₁ := L.interRestrict (subset_generate hB)
    have hP_sub : P ⊆ D₁.sets := fun A hA => subset_generate (hP A hA B hB)
    exact fun A hA => generate_le hP_sub hA
  -- Step 2: Every `A ∈ L` intersects every `B ∈ L` inside `L`.
  intro A B hA hB
  let D₂ := L.interRestrict hA
  have hP_sub : P ⊆ D₂.sets := by
    intro C hC
    change C ∩ A ∈ L.sets
    rw [Set.inter_comm]
    exact hstep1 C hC A hA
  have hBA : B ∩ A ∈ L.sets := generate_le hP_sub hB
  rwa [Set.inter_comm] at hBA

end DynkinSystem

/-- **Dynkin's π-λ Theorem (1959)** (proved 100% from scratch):
    If `P` is a π-system contained in a Dynkin system `D`, then the entire
    σ-algebra `MeasurableSpace.generateFrom P` is contained in `D`. -/
theorem dynkin_pi_lambda_theorem {P : Set (Set Ω)} (hP : IsPiSystem' P)
    (D : DynkinSystem Ω) (hPD : P ⊆ D.sets) :
    ∀ E : Set Ω, MeasurableSet[MeasurableSpace.generateFrom P] E → E ∈ D.sets := by
  let L := DynkinSystem.generate P
  let mL : MeasurableSpace Ω := L.toMeasurableSpace (DynkinSystem.generate_inter_closed hP)
  have hle : MeasurableSpace.generateFrom P ≤ mL :=
    MeasurableSpace.generateFrom_le fun E hE => DynkinSystem.subset_generate hE
  intro E hE
  exact DynkinSystem.generate_le hPD (hle E hE)

/-- **Uniqueness of Probability Measures on π-Systems**:
    If two probability measures `μ` and `ν` on `(Ω, m₀)` agree on a π-system `P` of
    `m₀`-measurable sets, then `μ E = ν E` for every `E ∈ generateFrom P`. -/
theorem probability_measure_eq_of_eq_on_piSystem [m₀ : MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {P : Set (Set Ω)} (hP : IsPiSystem' P) (hP_meas : ∀ A ∈ P, MeasurableSet[m₀] A)
    (heq : ∀ A ∈ P, μ A = ν A) :
    ∀ E : Set Ω, MeasurableSet[MeasurableSpace.generateFrom P] E → μ E = ν E := by
  let D : DynkinSystem Ω := {
    sets := {E | MeasurableSet[m₀] E ∧ μ E = ν E}
    univ_mem := ⟨MeasurableSet.univ, by simp⟩
    sdiff_mem := by
      intro A B ⟨hAm, hAeq⟩ ⟨hBm, hBeq⟩ hsub
      refine ⟨hBm.diff hAm, ?_⟩
      have hunion : (B \ A) ∪ A = B := Set.sdiff_union_of_subset hsub
      have hdisj : Disjoint (B \ A) A := disjoint_sdiff_self_left
      have hμ : μ (B \ A) + μ A = μ B := by
        rw [← measure_union hdisj hAm, hunion]
      have hν : ν (B \ A) + ν A = ν B := by
        rw [← measure_union hdisj hAm, hunion]
      rw [hBeq, hAeq] at hμ
      exact (ENNReal.add_left_inj (measure_ne_top ν A)).mp (hμ.trans hν.symm)
    iUnion_mono_mem := by
      intro f hf hmono
      refine ⟨MeasurableSet.iUnion fun n => (hf n).1, ?_⟩
      rw [hmono.measure_iUnion, hmono.measure_iUnion]
      congr 1
      ext n
      exact (hf n).2
  }
  have hPD : P ⊆ D.sets := fun A hA => ⟨hP_meas A hA, heq A hA⟩
  exact fun E hE => (dynkin_pi_lambda_theorem hP D hPD E hE).2

/-! ## Section 2: Independence Upgrade from π-Systems to σ-Algebras -/

/-- Two families of sets `𝒜, ℬ` are independent under `μ`. -/
def IndepSets' [MeasurableSpace Ω] (μ : Measure Ω) (𝒜 ℬ : Set (Set Ω)) : Prop :=
  ∀ A ∈ 𝒜, ∀ B ∈ ℬ, μ (A ∩ B) = μ A * μ B

/-- Two σ-algebras `m₁, m₂` are independent under `μ`. -/
def IndepSigma [MeasurableSpace Ω] (μ : Measure Ω) (m₁ m₂ : MeasurableSpace Ω) : Prop :=
  ∀ A B : Set Ω, MeasurableSet[m₁] A → MeasurableSet[m₂] B → μ (A ∩ B) = μ A * μ B

/-- For a fixed measurable set `B`, the collection `{A | m₀-measurable ∧ μ(A ∩ B) = μ A * μ B}`
    forms a Dynkin system under any probability measure `μ`. -/
def indepDynkin [m₀ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B : Set Ω} (hBm : MeasurableSet[m₀] B) : DynkinSystem Ω where
  sets := {A | MeasurableSet[m₀] A ∧ μ (A ∩ B) = μ A * μ B}
  univ_mem := ⟨MeasurableSet.univ, by simp⟩
  sdiff_mem := by
    intro A A' ⟨hAm, hAeq⟩ ⟨hA'm, hA'eq⟩ hsub
    refine ⟨hA'm.diff hAm, ?_⟩
    have hunion1 : (A' \ A) ∪ A = A' := Set.sdiff_union_of_subset hsub
    have hdisj1 : Disjoint (A' \ A) A := disjoint_sdiff_self_left
    have hadd1 : μ (A' \ A) + μ A = μ A' := by
      rw [← measure_union hdisj1 hAm, hunion1]
    have hunion2 : ((A' \ A) ∩ B) ∪ (A ∩ B) = A' ∩ B := by
      rw [← Set.union_inter_distrib_right, hunion1]
    have hdisj2 : Disjoint ((A' \ A) ∩ B) (A ∩ B) :=
      hdisj1.mono Set.inter_subset_left Set.inter_subset_left
    have hadd2 : μ ((A' \ A) ∩ B) + μ (A ∩ B) = μ (A' ∩ B) := by
      rw [← measure_union hdisj2 (hAm.inter hBm), hunion2]
    have hcomb : μ ((A' \ A) ∩ B) + μ (A ∩ B) = μ (A' \ A) * μ B + μ (A ∩ B) := by
      calc μ ((A' \ A) ∩ B) + μ (A ∩ B)
          = μ (A' ∩ B) := hadd2
        _ = μ A' * μ B := hA'eq
        _ = (μ (A' \ A) + μ A) * μ B := by rw [hadd1]
        _ = μ (A' \ A) * μ B + μ A * μ B := add_mul _ _ _
        _ = μ (A' \ A) * μ B + μ (A ∩ B) := by rw [hAeq]
    exact (ENNReal.add_left_inj (measure_ne_top μ (A ∩ B))).mp hcomb
  iUnion_mono_mem := by
    intro f hf hmono
    refine ⟨MeasurableSet.iUnion fun n => (hf n).1, ?_⟩
    have hmonoB : Monotone (fun n => f n ∩ B) :=
      fun _ _ hij => Set.inter_subset_inter_left B (hmono hij)
    rw [Set.iUnion_inter, hmonoB.measure_iUnion, hmono.measure_iUnion, ENNReal.iSup_mul]
    congr 1
    ext n
    exact (hf n).2

/-- **Independence Upgrade Theorem**: If two π-systems `P₁, P₂` of `m₀`-measurable sets
    are independent under a probability measure `μ`, then their generated σ-algebras
    `generateFrom P₁` and `generateFrom P₂` are independent. -/
theorem indep_generateFrom_of_indep_piSystem [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P₁ P₂ : Set (Set Ω)} (hP₁ : IsPiSystem' P₁) (hP₂ : IsPiSystem' P₂)
    (hP₁_meas : ∀ A ∈ P₁, MeasurableSet[m₀] A)
    (hP₂_meas : ∀ B ∈ P₂, MeasurableSet[m₀] B)
    (hind : IndepSets' μ P₁ P₂) :
    IndepSigma μ (MeasurableSpace.generateFrom P₁) (MeasurableSpace.generateFrom P₂) := by
  have hm₁_le : MeasurableSpace.generateFrom P₁ ≤ m₀ :=
    MeasurableSpace.generateFrom_le hP₁_meas
  -- Step 1: Fix `B ∈ P₂` and upgrade `P₁` to `generateFrom P₁`.
  have hstep1 : ∀ B ∈ P₂, ∀ A : Set Ω,
      MeasurableSet[MeasurableSpace.generateFrom P₁] A → μ (A ∩ B) = μ A * μ B := by
    intro B hB
    let D₁ := indepDynkin μ (hP₂_meas B hB)
    have hsub₁ : P₁ ⊆ D₁.sets := fun A hA => ⟨hP₁_meas A hA, hind A hA B hB⟩
    exact fun A hA => (dynkin_pi_lambda_theorem hP₁ D₁ hsub₁ A hA).2
  -- Step 2: Fix `A ∈ generateFrom P₁` and upgrade `P₂` to `generateFrom P₂`.
  intro A B hA hB
  let D₂ := indepDynkin μ (hm₁_le A hA)
  have hsub₂ : P₂ ⊆ D₂.sets := fun C hC =>
    ⟨hP₂_meas C hC, by rw [Set.inter_comm, mul_comm]; exact hstep1 C hC A hA⟩
  have hBA := (dynkin_pi_lambda_theorem hP₂ D₂ hsub₂ B hB).2
  rwa [Set.inter_comm, mul_comm] at hBA

/-! ## Section 3: Mutually Independent Sub-σ-Algebras & Kolmogorov's Zero-One Law (1933) -/

/-- A sequence of sub-σ-algebras `m : ℕ → MeasurableSpace Ω` is **mutually independent**
    under `μ` if every finite intersection of events from distinct indices factorizes. -/
def MutIndepSigma [MeasurableSpace Ω] (μ : Measure Ω) (m : ℕ → MeasurableSpace Ω) : Prop :=
  ∀ (s : Finset ℕ) (E : ℕ → Set Ω),
    (∀ i ∈ s, MeasurableSet[m i] (E i)) →
    μ (⋂ i ∈ s, E i) = ∏ i ∈ s, μ (E i)

/-- The π-system of finite intersections of events from indices in `S : Set ℕ`. -/
def finInterPi (m : ℕ → MeasurableSpace Ω) (S : Set ℕ) : Set (Set Ω) :=
  {E | ∃ (s : Finset ℕ) (A : ℕ → Set Ω),
    (∀ i ∈ s, i ∈ S) ∧ (∀ i ∈ s, MeasurableSet[m i] (A i)) ∧ E = ⋂ i ∈ s, A i}

/-- The σ-algebra generated by a block `S : Set ℕ` of sub-σ-algebras: `⨆ i ∈ S, m i`. -/
abbrev blockSigma (m : ℕ → MeasurableSpace Ω) (S : Set ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ S, m i

/-- The **tail σ-algebra** of `m : ℕ → MeasurableSpace Ω`:
    `⋂ₙ σ(mₙ, mₙ₊₁, ...) = ⨅ n, ⨆ k ∈ {k | n ≤ k}, m k`. -/
abbrev tailSigma (m : ℕ → MeasurableSpace Ω) : MeasurableSpace Ω :=
  ⨅ n : ℕ, blockSigma m {k : ℕ | n ≤ k}

/-- `finInterPi m S` is always a π-system. -/
lemma isPiSystem_finInterPi (m : ℕ → MeasurableSpace Ω) (S : Set ℕ) :
    IsPiSystem' (finInterPi m S) := by
  classical
  rintro E₁ ⟨s₁, A₁, hs₁S, hA₁, rfl⟩ E₂ ⟨s₂, A₂, hs₂S, hA₂, rfl⟩
  let A : ℕ → Set Ω := fun i =>
    (if i ∈ s₁ then A₁ i else Set.univ) ∩ (if i ∈ s₂ then A₂ i else Set.univ)
  refine ⟨s₁ ∪ s₂, A, ?_, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact hs₁S i h
    · exact hs₂S i h
  · intro i _
    refine MeasurableSet.inter ?_ ?_
    · by_cases h1 : i ∈ s₁
      · simp only [h1, ↓reduceIte]; exact hA₁ i h1
      · simp only [h1, ↓reduceIte]; exact MeasurableSet.univ
    · by_cases h2 : i ∈ s₂
      · simp only [h2, ↓reduceIte]; exact hA₂ i h2
      · simp only [h2, ↓reduceIte]; exact MeasurableSet.univ
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union, A]
    constructor
    · rintro ⟨h1, h2⟩ i _
      constructor
      · by_cases hi1 : i ∈ s₁
        · simp only [hi1, ↓reduceIte]; exact h1 i hi1
        · simp only [hi1, ↓reduceIte]; trivial
      · by_cases hi2 : i ∈ s₂
        · simp only [hi2, ↓reduceIte]; exact h2 i hi2
        · simp only [hi2, ↓reduceIte]; trivial
    · intro h
      refine ⟨fun i hi1 => ?_, fun i hi2 => ?_⟩
      · have := (h i (Or.inl hi1)).1
        simpa only [hi1, ↓reduceIte] using this
      · have := (h i (Or.inr hi2)).2
        simpa only [hi2, ↓reduceIte] using this

/-- Every set in `finInterPi m S` is measurable in `m₀` whenever `∀ n, m n ≤ m₀`. -/
lemma finInterPi_measurable [m₀ : MeasurableSpace Ω] {m : ℕ → MeasurableSpace Ω}
    (hm : ∀ n, m n ≤ m₀) (S : Set ℕ) :
    ∀ E ∈ finInterPi m S, MeasurableSet[m₀] E := by
  rintro E ⟨s, A, _, hA, rfl⟩
  exact Finset.measurableSet_biInter s fun i hi => hm i (A i) (hA i hi)

/-- `generateFrom (finInterPi m S)` equals the block σ-algebra `blockSigma m S = ⨆ i ∈ S, m i`. -/
lemma generateFrom_finInterPi_eq (m : ℕ → MeasurableSpace Ω) (S : Set ℕ) :
    MeasurableSpace.generateFrom (finInterPi m S) = blockSigma m S := by
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le ?_
    rintro E ⟨s, A, hsS, hA, rfl⟩
    refine Finset.measurableSet_biInter s fun i hi => ?_
    have hle : m i ≤ blockSigma m S := le_iSup₂ (f := fun j (_ : j ∈ S) => m j) i (hsS i hi)
    exact hle (A i) (hA i hi)
  · refine iSup₂_le fun i hi => ?_
    intro E hE
    refine MeasurableSpace.measurableSet_generateFrom ?_
    refine ⟨{i}, fun _ => E, ?_, ?_, ?_⟩
    · intro j hj; rw [Finset.mem_singleton.mp hj]; exact hi
    · intro j hj; rw [Finset.mem_singleton.mp hj]; exact hE
    · simp

/-- **Disjoint-Block Independence Theorem**: For a mutually independent sequence of
    sub-σ-algebras `m`, disjoint index blocks `S` and `T` generate independent σ-algebras. -/
theorem indep_disjoint_blocks [m₀ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : ℕ → MeasurableSpace Ω} (hm : ∀ n, m n ≤ m₀) (hind : MutIndepSigma μ m)
    {S T : Set ℕ} (hdisj : Disjoint S T) :
    IndepSigma μ (blockSigma m S) (blockSigma m T) := by
  rw [← generateFrom_finInterPi_eq m S, ← generateFrom_finInterPi_eq m T]
  refine indep_generateFrom_of_indep_piSystem μ
    (isPiSystem_finInterPi m S) (isPiSystem_finInterPi m T)
    (finInterPi_measurable hm S) (finInterPi_measurable hm T) ?_
  classical
  rintro E₁ ⟨s₁, A₁, hs₁S, hA₁, rfl⟩ E₂ ⟨s₂, A₂, hs₂T, hA₂, rfl⟩
  have hs_disj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact Set.disjoint_left.mp hdisj (hs₁S i hi1) (hs₂T i hi2)
  let A : ℕ → Set Ω := fun i => if i ∈ s₁ then A₁ i else A₂ i
  have hA_meas : ∀ i ∈ s₁ ∪ s₂, MeasurableSet[m i] (A i) := by
    intro i hi
    rcases Finset.mem_union.mp hi with h1 | h2
    · simp only [A, h1, ↓reduceIte]; exact hA₁ i h1
    · have hnot1 : i ∉ s₁ := Finset.disjoint_right.mp hs_disj h2
      simp only [A, hnot1, ↓reduceIte]; exact hA₂ i h2
  have hinter_eq : (⋂ i ∈ s₁, A₁ i) ∩ (⋂ i ∈ s₂, A₂ i) = ⋂ i ∈ s₁ ∪ s₂, A i := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union, A]
    constructor
    · rintro ⟨h1, h2⟩ i (hi1 | hi2)
      · simp only [hi1, ↓reduceIte]; exact h1 i hi1
      · have hnot1 : i ∉ s₁ := Finset.disjoint_right.mp hs_disj hi2
        simp only [hnot1, ↓reduceIte]; exact h2 i hi2
    · intro h
      refine ⟨fun i hi1 => ?_, fun i hi2 => ?_⟩
      · have := h i (Or.inl hi1)
        simpa only [hi1, ↓reduceIte] using this
      · have hnot1 : i ∉ s₁ := Finset.disjoint_right.mp hs_disj hi2
        have := h i (Or.inr hi2)
        simpa only [hnot1, ↓reduceIte] using this
  rw [hinter_eq, hind (s₁ ∪ s₂) A hA_meas, Finset.prod_union hs_disj,
      hind s₁ A₁ hA₁, hind s₂ A₂ hA₂]
  congr 1
  · refine Finset.prod_congr rfl fun i hi1 => ?_
    simp only [A, hi1, ↓reduceIte]
  · refine Finset.prod_congr rfl fun i hi2 => ?_
    have hnot1 : i ∉ s₁ := Finset.disjoint_right.mp hs_disj hi2
    simp only [A, hnot1, ↓reduceIte]

/-- **Kolmogorov's Zero-One Law (1933)** (proved 100% from scratch):
    For any probability measure `μ` and mutually independent sequence of sub-σ-algebras
    `m : ℕ → MeasurableSpace Ω`, every event `A` in the tail σ-algebra `tailSigma m`
    has probability `0` or `1`. -/
theorem kolmogorov_zero_one_law [m₀ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : ℕ → MeasurableSpace Ω} (hm : ∀ n, m n ≤ m₀) (hind : MutIndepSigma μ m)
    {A : Set Ω} (hA : MeasurableSet[tailSigma m] A) :
    μ A = 0 ∨ μ A = 1 := by
  have htail_le_block : ∀ n : ℕ, tailSigma m ≤ blockSigma m {k : ℕ | n ≤ k} :=
    fun n => iInf_le (fun k => blockSigma m {j : ℕ | k ≤ j}) n
  have hblock_le_m0 : ∀ S : Set ℕ, blockSigma m S ≤ m₀ :=
    fun S => iSup₂_le fun i _ => hm i
  have hA_m0 : MeasurableSet[m₀] A := hblock_le_m0 _ A (htail_le_block 0 A hA)
  -- Step 1: `A` is independent of every event in the π-system `finInterPi m Set.univ`.
  have hA_ind_pi : ∀ E ∈ finInterPi m Set.univ, μ (E ∩ A) = μ E * μ A := by
    rintro E ⟨s, B, _, hB, rfl⟩
    let N := s.sup id + 1
    have hdisj : Disjoint {i : ℕ | i < N} {k : ℕ | N ≤ k} := by
      rw [Set.disjoint_left]
      intro i hi1 hi2
      change i < N at hi1
      change N ≤ i at hi2
      omega
    have hE_meas : MeasurableSet[blockSigma m {i : ℕ | i < N}] (⋂ i ∈ s, B i) := by
      refine Finset.measurableSet_biInter s fun i hi => ?_
      have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      have hle : m i ≤ blockSigma m {j : ℕ | j < N} :=
        le_iSup₂ (f := fun j (_ : j ∈ {j : ℕ | j < N}) => m j) i hiN
      exact hle (B i) (hB i hi)
    have hA_tailN : MeasurableSet[blockSigma m {k : ℕ | N ≤ k}] A := htail_le_block N A hA
    exact indep_disjoint_blocks μ hm hind hdisj _ A hE_meas hA_tailN
  -- Step 2: By Dynkin's π-λ theorem, `A` is independent of `blockSigma m Set.univ`.
  let D := indepDynkin μ hA_m0
  have hsub : finInterPi m Set.univ ⊆ D.sets :=
    fun E hE => ⟨finInterPi_measurable hm Set.univ E hE, hA_ind_pi E hE⟩
  have hA_ind_full : ∀ E : Set Ω, MeasurableSet[blockSigma m Set.univ] E → μ (E ∩ A) = μ E * μ A := by
    intro E hE
    rw [← generateFrom_finInterPi_eq m Set.univ] at hE
    exact (dynkin_pi_lambda_theorem (isPiSystem_finInterPi m Set.univ) D hsub E hE).2
  -- Step 3: `A` itself lies in `blockSigma m Set.univ`, so `μ A = μ A * μ A`.
  have hA_full : MeasurableSet[blockSigma m Set.univ] A := by
    have hsub0 : blockSigma m {k : ℕ | 0 ≤ k} ≤ blockSigma m Set.univ :=
      iSup₂_le fun i _ => le_iSup₂ (f := fun j (_ : j ∈ (Set.univ : Set ℕ)) => m j) i trivial
    exact hsub0 A (htail_le_block 0 A hA)
  have hself : μ A = μ A * μ A := by
    have h := hA_ind_full A hA_full
    rwa [Set.inter_self] at h
  -- Step 4: On `[0, 1]` in `ENNReal`, `p = p * p` forces `p = 0 ∨ p = 1`.
  have hfin : μ A ≠ ⊤ := measure_ne_top μ A
  have hreal : (μ A).toReal = (μ A).toReal * (μ A).toReal := by
    have h := congrArg ENNReal.toReal hself
    rwa [ENNReal.toReal_mul] at h
  have hzero_or_one : (μ A).toReal = 0 ∨ (μ A).toReal = 1 := by
    have hfac : (μ A).toReal * ((μ A).toReal - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  rcases hzero_or_one with h0 | h1
  · left
    exact (ENNReal.toReal_eq_zero_iff (μ A)).mp h0 |>.resolve_right hfin
  · right
    rw [← ENNReal.ofReal_toReal hfin, h1, ENNReal.ofReal_one]

/-! ## Section 4: Tail-Measurable Real Random Variables Are Almost Surely Constant -/

/-- **Tail-Measurable Random Variables Are A.S. Constant**:
    If `f : Ω → ℝ` is measurable with respect to `tailSigma m` for a mutually
    independent sequence `m` of sub-σ-algebras, then there exists `c : ℝ` such that
    `f ω = c` for `μ`-almost every `ω`. -/
theorem tail_measurable_ae_const [m₀ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : ℕ → MeasurableSpace Ω} (hm : ∀ n, m n ≤ m₀) (hind : MutIndepSigma μ m)
    {f : Ω → ℝ} (hf : Measurable[tailSigma m] f) :
    ∃ c : ℝ, ∀ᵐ ω ∂μ, f ω = c := by
  have htail_le_m0 : tailSigma m ≤ m₀ :=
    le_trans (iInf_le (fun k => blockSigma m {j : ℕ | k ≤ j}) 0) (iSup₂_le fun i _ => hm i)
  have hIic_tail : ∀ t : ℝ, MeasurableSet[tailSigma m] {ω | f ω ≤ t} := fun t =>
    hf measurableSet_Iic
  have h01 : ∀ t : ℝ, μ {ω | f ω ≤ t} = 0 ∨ μ {ω | f ω ≤ t} = 1 := fun t =>
    kolmogorov_zero_one_law μ hm hind (hIic_tail t)
  let S : Set ℝ := {t : ℝ | μ {ω | f ω ≤ t} = 1}
  -- `S` is nonempty because `⋃ n : ℕ, {f ≤ n} = univ`.
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ n : ℕ, μ {ω | f ω ≤ (n : ℝ)} = 0 := by
      intro n
      rcases h01 (n : ℝ) with h0 | h1
      · exact h0
      · exfalso
        have hmem : (n : ℝ) ∈ S := h1
        rw [hemp] at hmem
        exact hmem
    have hunion : (⋃ n : ℕ, {ω | f ω ≤ (n : ℝ)}) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge (f ω)
      exact ⟨n, hn⟩
    have h1 : μ Set.univ = 0 := by
      rw [← hunion]
      exact measure_iUnion_null hall0
    simp at h1
  -- `S` is bounded below because `⋃ n : ℕ, {-(n : ℝ) < f} = univ`.
  have hS_bdd : BddBelow S := by
    have hex0 : ∃ n : ℕ, μ {ω | f ω ≤ -(n : ℝ)} = 0 := by
      by_contra hall1
      push Not at hall1
      have hcomp0 : ∀ n : ℕ, μ {ω | -(n : ℝ) < f ω} = 0 := by
        intro n
        have h1 : μ {ω | f ω ≤ -(n : ℝ)} = 1 := (h01 (-(n : ℝ))).resolve_left (hall1 n)
        have hmeas : MeasurableSet[m₀] {ω | f ω ≤ -(n : ℝ)} := htail_le_m0 _ (hIic_tail _)
        have heq_compl : {ω | -(n : ℝ) < f ω} = {ω | f ω ≤ -(n : ℝ)}ᶜ := by
          ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
        rw [heq_compl, prob_compl_eq_one_sub hmeas, h1, tsub_self]
      have hunion : (⋃ n : ℕ, {ω | -(n : ℝ) < f ω}) = Set.univ := by
        ext ω
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_gt (-f ω)
        exact ⟨n, by linarith⟩
      have h1 : μ Set.univ = 0 := by
        rw [← hunion]
        exact measure_iUnion_null hcomp0
      simp at h1
    obtain ⟨N, hN0⟩ := hex0
    refine ⟨-(N : ℝ), fun t ht => ?_⟩
    by_contra hlt
    push Not at hlt
    have hsub : {ω | f ω ≤ t} ⊆ {ω | f ω ≤ -(N : ℝ)} := fun ω hω => le_trans hω (le_of_lt hlt)
    have hle : μ {ω | f ω ≤ t} ≤ μ {ω | f ω ≤ -(N : ℝ)} := measure_mono hsub
    have ht1 : μ {ω | f ω ≤ t} = 1 := ht
    rw [ht1, hN0] at hle
    exact absurd hle (by simp)
  -- Let `c = sInf S`. Then `f = c` almost surely!
  let c : ℝ := sInf S
  refine ⟨c, ?_⟩
  rw [ae_iff]
  have hupper_null : ∀ n : ℕ, μ {ω | c + 1 / ((n : ℝ) + 1) < f ω} = 0 := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨t, htS, htc⟩ := Real.lt_sInf_add_pos hS_ne hpos
    have hsub : {ω | f ω ≤ t} ⊆ {ω | f ω ≤ c + 1 / ((n : ℝ) + 1)} :=
      fun ω hω => le_trans hω (le_of_lt htc)
    have hge1 : 1 ≤ μ {ω | f ω ≤ c + 1 / ((n : ℝ) + 1)} := by
      have ht1 : μ {ω | f ω ≤ t} = 1 := htS
      calc (1 : ENNReal) = μ {ω | f ω ≤ t} := ht1.symm
        _ ≤ μ {ω | f ω ≤ c + 1 / ((n : ℝ) + 1)} := measure_mono hsub
    have heq1 : μ {ω | f ω ≤ c + 1 / ((n : ℝ) + 1)} = 1 :=
      le_antisymm (prob_le_one) hge1
    have hmeas : MeasurableSet[m₀] {ω | f ω ≤ c + 1 / ((n : ℝ) + 1)} :=
      htail_le_m0 _ (hIic_tail _)
    have heq_compl : {ω | c + 1 / ((n : ℝ) + 1) < f ω} = {ω | f ω ≤ c + 1 / ((n : ℝ) + 1)}ᶜ := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [heq_compl, prob_compl_eq_one_sub hmeas, heq1, tsub_self]
  have hlower_null : ∀ n : ℕ, μ {ω | f ω ≤ c - 1 / ((n : ℝ) + 1)} = 0 := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hnotS : c - 1 / ((n : ℝ) + 1) ∉ S := fun hmem => by
      have hle : c ≤ c - 1 / ((n : ℝ) + 1) := csInf_le hS_bdd hmem
      linarith
    exact (h01 (c - 1 / ((n : ℝ) + 1))).resolve_right hnotS
  have hcover : {ω | ¬ f ω = c} ⊆
      (⋃ n : ℕ, {ω | c + 1 / ((n : ℝ) + 1) < f ω}) ∪
      (⋃ n : ℕ, {ω | f ω ≤ c - 1 / ((n : ℝ) + 1)}) := by
    intro ω hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · right
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (c - f ω))
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      change f ω ≤ c - 1 / ((n : ℝ) + 1)
      have h1 : 1 < (n : ℝ) * (c - f ω) := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn
      have h2 : 1 / ((n : ℝ) + 1) ≤ c - f ω := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sub_pos.mpr hlt]
      linarith
    · left
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (f ω - c))
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      change c + 1 / ((n : ℝ) + 1) < f ω
      have h1 : 1 < (n : ℝ) * (f ω - c) := (div_lt_iff₀ (sub_pos.mpr hgt)).mp hn
      have h2 : 1 / ((n : ℝ) + 1) < f ω - c := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [sub_pos.mpr hgt]
      linarith
  have hunion_null :
      μ ((⋃ n : ℕ, {ω | c + 1 / ((n : ℝ) + 1) < f ω}) ∪
         (⋃ n : ℕ, {ω | f ω ≤ c - 1 / ((n : ℝ) + 1)})) = 0 := by
    refine le_antisymm ?_ zero_le
    calc μ ((⋃ n : ℕ, {ω | c + 1 / ((n : ℝ) + 1) < f ω}) ∪
            (⋃ n : ℕ, {ω | f ω ≤ c - 1 / ((n : ℝ) + 1)}))
        ≤ μ (⋃ n : ℕ, {ω | c + 1 / ((n : ℝ) + 1) < f ω}) +
          μ (⋃ n : ℕ, {ω | f ω ≤ c - 1 / ((n : ℝ) + 1)}) := measure_union_le _ _
      _ = 0 + 0 := by rw [measure_iUnion_null hupper_null, measure_iUnion_null hlower_null]
      _ = 0 := add_zero 0
  exact measure_mono_null hcover hunion_null

end KolmogorovZeroOne
