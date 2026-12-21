import Mathlib

/-!
# Fundamental Theorem of Algebra (1799), Heine-Borel & Bolzano-Weierstrass Compactness,
# & Extreme/Intermediate Value Theorems in Standalone Lean 4 + Mathlib

Machine-checked formalization of three cornerstone theorems of classical analysis and algebra:

1. **Fundamental Theorem of Algebra (Gauss 1799)** (`fundamental_theorem_of_algebra`):
   for EVERY nonconstant complex polynomial `p : Polynomial ℂ` (`0 < p.natDegree`):
   - `∃ z : ℂ, p.IsRoot z`,
   - `p.roots.card = p.natDegree` (exact root multiplicity count), AND
   - `p = Polynomial.C p.leadingCoeff * (p.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod`!

2. **Heine-Borel & Bolzano-Weierstrass Compactness (`heine_borel_and_bolzano_weierstrass`)**:
   in Euclidean `ℝ^n` (`Fin n → ℝ`), a subset `s` is compact IF AND ONLY IF it is closed and
   bounded, AND every sequence in a closed bounded subset `s` admits a convergent subsequence
   with limit in `s`!

3. **Extreme Value & Intermediate Value Theorems (`extreme_and_intermediate_value`)**:
   every continuous `f : ℝ → ℝ` on `[a, b]` (`a ≤ b`) attains both its global maximum and global
   minimum on `[a, b]` AND takes every intermediate value `y` with `f a ≤ y ≤ f b`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace FundamentalAlgebraHeineBorel

/-! ### Section 1: Fundamental Theorem of Algebra (Gauss 1799) -/

/-- **Fundamental Theorem of Algebra (Gauss 1799, Root Existence & Full Linear Factorization)**:
    for EVERY nonconstant complex polynomial `p : Polynomial ℂ` (`0 < p.natDegree`):
    1. `∃ z : ℂ, p.IsRoot z` (existence of a complex root),
    2. `p.roots.card = p.natDegree` (exact count of complex roots with multiplicity), AND
    3. `Polynomial.C p.leadingCoeff * (p.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod = p`! -/
theorem fundamental_theorem_of_algebra (p : Polynomial ℂ) (hdeg : 0 < p.natDegree) :
    (∃ z : ℂ, p.IsRoot z) ∧
    p.roots.card = p.natDegree ∧
    Polynomial.C p.leadingCoeff * (p.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod = p := by
  have hdeg_gt0 : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hdeg
  have hroot : ∃ z : ℂ, p.IsRoot z := Complex.exists_root hdeg_gt0
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = p.natDegree := Polynomial.Splits.natDegree_eq_card_roots hsplit |>.symm
  have hfac : Polynomial.C p.leadingCoeff *
      (p.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod = p :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  exact ⟨hroot, hcard, hfac⟩

/-! ### Section 2: Heine-Borel & Bolzano-Weierstrass Compactness in `ℝ^n` -/

/-- **Heine-Borel & Bolzano-Weierstrass Compactness Theorems in `ℝ^n`**:
    for ANY subset `s : Set (Fin n → ℝ)`:
    1. **Heine-Borel**: `IsCompact s ↔ IsClosed s ∧ Bornology.IsBounded s`;
    2. **Bolzano-Weierstrass**: if `s` is closed and bounded and `u : ℕ → Fin n → ℝ` lies in `s`,
       there exist `x ∈ s` and a strictly increasing `φ : ℕ → ℕ` such that `u ∘ φ` converges to `x`! -/
theorem heine_borel_and_bolzano_weierstrass {n : ℕ} (s : Set (Fin n → ℝ)) :
    (IsCompact s ↔ IsClosed s ∧ Bornology.IsBounded s) ∧
    (IsClosed s → Bornology.IsBounded s →
      ∀ u : ℕ → Fin n → ℝ, (∀ k, u k ∈ s) →
        ∃ x ∈ s, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (u ∘ φ) Filter.atTop (nhds x)) := by
  refine ⟨Metric.isCompact_iff_isClosed_bounded, fun hcl hbd u hu => ?_⟩
  have hcomp : IsCompact s := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hcl, hbd⟩
  exact hcomp.tendsto_subseq hu

/-! ### Section 3: Extreme Value & Intermediate Value Theorems -/

/-- **Extreme Value & Intermediate Value Theorems on `[a, b]`**:
    for ANY continuous `f : ℝ → ℝ` on `[a, b]` with `a ≤ b`:
    1. `f` attains its global maximum on `[a, b]`,
    2. `f` attains its global minimum on `[a, b]`, AND
    3. for every `y` with `f a ≤ y ≤ f b`, `∃ c ∈ Set.Icc a b, f c = y`! -/
theorem extreme_and_intermediate_value (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    (∃ xmax ∈ Set.Icc a b, IsMaxOn f (Set.Icc a b) xmax) ∧
    (∃ xmin ∈ Set.Icc a b, IsMinOn f (Set.Icc a b) xmin) ∧
    (∀ y : ℝ, f a ≤ y → y ≤ f b → ∃ c ∈ Set.Icc a b, f c = y) := by
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  refine ⟨isCompact_Icc.exists_isMaxOn hne hf, isCompact_Icc.exists_isMinOn hne hf, ?_⟩
  intro y hay hyb
  exact intermediate_value_Icc hab hf ⟨hay, hyb⟩

end FundamentalAlgebraHeineBorel
