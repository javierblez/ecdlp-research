import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic

namespace B51E_1

open Finset

/-- Haböck (2022) `LogUp` Logarithmic-Derivative Lookup Argument over ANY `Field F`:
    Exact Rational-Sum Completeness, Multiplicity Conservation & Degree-2 Helper-Column Reduction. -/
theorem habock_logup_lookup_argument
    {ι κ F : Type*} [DecidableEq ι] [DecidableEq κ] [Field F]
    (A : Finset ι) (B : Finset κ) (f : ι → F) (t : κ → F) (idx : ι → κ)
    (hmaps : ∀ i ∈ A, idx i ∈ B)
    (heq : ∀ i ∈ A, f i = t (idx i)) :
    let m : κ → ℕ := fun j => (A.filter (fun i => idx i = j)).card
    (∑ j ∈ B, m j = A.card) ∧
    (∀ X : F, ∑ i ∈ A, (X + f i)⁻¹ = ∑ j ∈ B, (m j : F) * (X + t j)⁻¹) ∧
    (∀ (X : F) (h : ι → F) (g : κ → F),
      (∀ i ∈ A, X + f i ≠ 0) → (∀ j ∈ B, X + t j ≠ 0) →
      (∀ i ∈ A, h i * (X + f i) = 1) → (∀ j ∈ B, g j * (X + t j) = (m j : F)) →
      ∑ i ∈ A, h i = ∑ j ∈ B, g j) := by
  dsimp only
  have hcard : ∑ j ∈ B, (A.filter (fun i => idx i = j)).card = A.card := by
    have h1 := sum_fiberwise_of_maps_to (s := A) (t := B) (g := idx) hmaps (fun _ => (1 : ℕ))
    simpa [sum_const, nsmul_eq_mul, mul_one] using h1
  have hrat : ∀ X : F, ∑ i ∈ A, (X + f i)⁻¹ =
      ∑ j ∈ B, ((A.filter (fun i => idx i = j)).card : F) * (X + t j)⁻¹ := by
    intro X
    have hrew : ∑ i ∈ A, (X + f i)⁻¹ = ∑ i ∈ A, (X + t (idx i))⁻¹ :=
      sum_congr rfl fun i hi => by rw [heq i hi]
    rw [hrew, ← sum_fiberwise_of_maps_to (s := A) (t := B) (g := idx) hmaps (fun i => (X + t (idx i))⁻¹)]
    refine sum_congr rfl fun j _ => ?_
    have hconst : ∑ i ∈ A.filter (fun i => idx i = j), (X + t (idx i))⁻¹ =
        ∑ _i ∈ A.filter (fun i => idx i = j), (X + t j)⁻¹ :=
      sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    rw [hconst, sum_const, nsmul_eq_mul]
  refine ⟨hcard, hrat, ?_⟩
  intro X h g hnf hnt hh hg
  have hh_eq : ∑ i ∈ A, h i = ∑ i ∈ A, (X + f i)⁻¹ :=
    sum_congr rfl fun i hi => eq_inv_of_mul_eq_one_left (hh i hi)
  have hg_eq : ∑ j ∈ B, g j = ∑ j ∈ B, ((A.filter (fun i => idx i = j)).card : F) * (X + t j)⁻¹ :=
    sum_congr rfl fun j hj => by
      have hdiv : g j = ((A.filter (fun i => idx i = j)).card : F) / (X + t j) :=
        eq_div_of_mul_eq (hnt j hj) (hg j hj)
      rw [hdiv, div_eq_mul_inv]
  rw [hh_eq, hg_eq, hrat X]

end B51E_1
