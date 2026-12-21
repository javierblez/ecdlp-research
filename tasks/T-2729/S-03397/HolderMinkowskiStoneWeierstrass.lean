import Mathlib

/-!
# Hölder's Inequality (1889), Minkowski's `L^p` Triangle Inequality (1896),
# & Stone-Weierstrass Uniform Approximation Theorem (1937) in Standalone Lean 4 + Mathlib

Machine-checked formalization of three fundamental theorems of real and functional analysis:

1. **Hölder's Inequality (`holder_inequality_finset`)**:
   for ANY conjugate exponents `p, q : ℝ` (`p.HolderConjugate q`) and nonnegative sequences
   `f, g : ι → ℝ` on a finite index set `s : Finset ι`:
   **`∑ i ∈ s, f i * g i ≤ (∑ i ∈ s, f i ^ p) ^ (1 / p) * (∑ i ∈ s, g i ^ q) ^ (1 / q)`**!

2. **Minkowski's `L^p` Triangle Inequality (`minkowski_lp_triangle_inequality`)**:
   for ANY `p : ℝ` with `1 ≤ p` and nonnegative `f, g : ι → ℝ` on `s : Finset ι`:
   **`(∑ i ∈ s, (f i + g i) ^ p) ^ (1 / p) ≤ (∑ i ∈ s, f i ^ p) ^ (1 / p) + (∑ i ∈ s, g i ^ p) ^ (1 / p)`**!

3. **Stone-Weierstrass Uniform Approximation Theorem (`stone_weierstrass_density`)**:
   for ANY compact topological space `X` and subalgebra `A : Subalgebra ℝ C(X, ℝ)` that separates
   points (`A.SeparatesPoints`), `A` is topologically dense in `C(X, ℝ)` — equivalently, for EVERY
   continuous `f : C(X, ℝ)` and `ε > 0`, there exists `g ∈ A` with **`∀ x : X, |f x - g x| < ε`**!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace HolderMinkowskiStoneWeierstrass

/-! ### Section 1: Hölder's Inequality (1889) -/

/-- **Hölder's Finite Inequality (1889)**:
    for ANY conjugate exponents `p, q : ℝ` (`p.HolderConjugate q`) and nonnegative `f, g : ι → ℝ`:
    `∑ i ∈ s, f i * g i ≤ (∑ i ∈ s, f i ^ p) ^ (1 / p) * (∑ i ∈ s, g i ^ q) ^ (1 / q)`! -/
theorem holder_inequality_finset {ι : Type*} (s : Finset ι) {p q : ℝ}
    (hpq : p.HolderConjugate q) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ i ∈ s, f i * g i) ≤
      (∑ i ∈ s, f i ^ p) ^ (1 / p) * (∑ i ∈ s, g i ^ q) ^ (1 / q) := by
  have h := Real.inner_le_Lp_mul_Lq s f g hpq
  have h1 : (∑ i ∈ s, |f i| ^ p) = ∑ i ∈ s, f i ^ p :=
    Finset.sum_congr rfl fun i hi => by rw [abs_of_nonneg (hf i hi)]
  have h2 : (∑ i ∈ s, |g i| ^ q) = ∑ i ∈ s, g i ^ q :=
    Finset.sum_congr rfl fun i hi => by rw [abs_of_nonneg (hg i hi)]
  simpa only [h1, h2] using h

/-! ### Section 2: Minkowski's `L^p` Triangle Inequality (1896) -/

/-- **Minkowski's Finite `L^p` Triangle Inequality (1896)**:
    for ANY `1 ≤ p` and nonnegative `f, g : ι → ℝ`:
    `(∑ i ∈ s, (f i + g i) ^ p) ^ (1 / p) ≤ (∑ i ∈ s, f i ^ p) ^ (1 / p) + (∑ i ∈ s, g i ^ p) ^ (1 / p)`! -/
theorem minkowski_lp_triangle_inequality {ι : Type*} (s : Finset ι) {p : ℝ}
    (hp : 1 ≤ p) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ i ∈ s, (f i + g i) ^ p) ^ (1 / p) ≤
      (∑ i ∈ s, f i ^ p) ^ (1 / p) + (∑ i ∈ s, g i ^ p) ^ (1 / p) := by
  have h := Real.Lp_add_le s f g hp
  have h1 : (∑ i ∈ s, |f i + g i| ^ p) = ∑ i ∈ s, (f i + g i) ^ p :=
    Finset.sum_congr rfl fun i hi => by rw [abs_of_nonneg (add_nonneg (hf i hi) (hg i hi))]
  have h2 : (∑ i ∈ s, |f i| ^ p) = ∑ i ∈ s, f i ^ p :=
    Finset.sum_congr rfl fun i hi => by rw [abs_of_nonneg (hf i hi)]
  have h3 : (∑ i ∈ s, |g i| ^ p) = ∑ i ∈ s, g i ^ p :=
    Finset.sum_congr rfl fun i hi => by rw [abs_of_nonneg (hg i hi)]
  simpa only [h1, h2, h3] using h

/-! ### Section 3: Stone-Weierstrass Uniform Approximation Theorem (1937) -/

/-- **Stone-Weierstrass Uniform Approximation Theorem (1937)**:
    if `X` is compact and `A : Subalgebra ℝ C(X, ℝ)` separates points, then:
    1. `A.topologicalClosure = ⊤`, AND
    2. for EVERY `f : C(X, ℝ)` and `ε > 0`, `∃ g ∈ A, ∀ x : X, |f x - g x| < ε`! -/
theorem stone_weierstrass_density {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (A : Subalgebra ℝ C(X, ℝ)) (hsep : A.SeparatesPoints) :
    A.topologicalClosure = ⊤ ∧
    ∀ (f : C(X, ℝ)) (ε : ℝ), 0 < ε → ∃ g ∈ A, ∀ x : X, |f x - g x| < ε := by
  have hcl : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  refine ⟨hcl, fun f ε hε => ?_⟩
  have hf_mem : f ∈ closure (A : Set C(X, ℝ)) := by
    change f ∈ A.topologicalClosure
    rw [hcl]; trivial
  rw [Metric.mem_closure_iff] at hf_mem
  obtain ⟨g, hgA, hdist⟩ := hf_mem ε hε
  refine ⟨g, hgA, fun x => ?_⟩
  have hpt : dist (f x) (g x) ≤ dist f g := ContinuousMap.dist_apply_le_dist x
  rw [Real.dist_eq] at hpt
  exact lt_of_le_of_lt hpt hdist

end HolderMinkowskiStoneWeierstrass
