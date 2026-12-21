import Mathlib

/-!
# Dedekind's Linear Independence of Characters (1894) & Jordan-Holder Theorem (1869/1889)

Standalone Lean 4 + Mathlib formalization with zero sorry/axioms:
1. `dedekind_characters_linear_independent`: **Dedekind's Lemma (1894)** proved 100% from scratch
   via strong induction on support cardinality (Artin's minimal-relation shift): for any monoid `G`
   and field `K`, any finite set of distinct monoid homomorphisms `G →* K` is `K`-linearly
   independent (both explicit `Finset` form and `LinearIndependent K` form).
2. `dedekind_field_embeddings_independent`: Corollary for field homomorphisms `K →+* L`: distinct
   field embeddings are `L`-linearly independent.
3. `jordan_holder_composition_series`: **Jordan-Holder Theorem (1869/1889)** — in every
   `JordanHolderLattice X` (covering normal subgroups of groups and submodules of modules), any two
   composition series with matching head and last elements have the same length and isomorphic
   composition factors up to permutation (`CompositionSeries.Equivalent s₁ s₂`).
-/

namespace JordanHolderDedekind

open Finset

private lemma dedekind_finset_aux {G K : Type*} [Monoid G] [Field K] [DecidableEq (G →* K)] :
    ∀ (n : ℕ) (s : Finset (G →* K)) (c : (G →* K) → K),
      s.card = n →
      (∀ g : G, ∑ χ ∈ s, c χ * χ g = 0) →
      ∀ χ ∈ s, c χ = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s c hcard hsum χ₀ hχ₀
    by_contra hc0
    -- Check if any OTHER character χ₁ ∈ s.erase χ₀ has c χ₁ ≠ 0
    by_cases hother : ∃ χ₁ ∈ s.erase χ₀, c χ₁ ≠ 0
    · obtain ⟨χ₁, hχ₁_mem, hc₁⟩ := hother
      have hne : χ₁ ≠ χ₀ := (Finset.mem_erase.mp hχ₁_mem).1
      have hex_g : ∃ g₀ : G, χ₁ g₀ ≠ χ₀ g₀ := by
        by_contra hall
        push Not at hall
        exact hne (MonoidHom.ext hall)
      obtain ⟨g₀, hg₀⟩ := hex_g
      let c' : (G →* K) → K := fun χ => c χ * (χ g₀ - χ₀ g₀)
      have hsum' : ∀ g : G, ∑ χ ∈ s.erase χ₀, c' χ * χ g = 0 := by
        intro g
        have hfull : ∑ χ ∈ s, c' χ * χ g = 0 := by
          have h1 : ∑ χ ∈ s, c χ * χ (g₀ * g) = 0 := hsum (g₀ * g)
          have h2 : ∑ χ ∈ s, c χ * χ g = 0 := hsum g
          have hexpand : ∑ χ ∈ s, c' χ * χ g =
              (∑ χ ∈ s, c χ * χ (g₀ * g)) - χ₀ g₀ * (∑ χ ∈ s, c χ * χ g) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun χ _ => ?_
            dsimp only [c']
            rw [map_mul]
            ring
          rw [hexpand, h1, h2, mul_zero, sub_zero]
        have hsplit := Finset.add_sum_erase s (fun χ => c' χ * χ g) hχ₀
        have hzero0 : c' χ₀ * χ₀ g = 0 := by simp [c']
        rw [hzero0, zero_add] at hsplit
        exact hsplit.trans hfull
      have hlt : (s.erase χ₀).card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hχ₀
      have hc'1 : c' χ₁ = 0 := ih (s.erase χ₀).card hlt (s.erase χ₀) c' rfl hsum' χ₁ hχ₁_mem
      dsimp only [c'] at hc'1
      rcases mul_eq_zero.mp hc'1 with h1 | h2
      · exact hc₁ h1
      · exact hg₀ (sub_eq_zero.mp h2)
    · push Not at hother
      have h1 : ∑ χ ∈ s, c χ * χ 1 = 0 := hsum 1
      rw [← Finset.add_sum_erase s (fun χ => c χ * χ 1) hχ₀] at h1
      have hrest : ∑ χ ∈ s.erase χ₀, c χ * χ 1 = 0 :=
        Finset.sum_eq_zero fun χ hχ => by rw [hother χ hχ, zero_mul]
      rw [hrest, add_zero, map_one, mul_one] at h1
      exact hc0 h1

/-- **Dedekind's Linear Independence of Characters (1894)** (proved 100% from scratch):
    For any monoid `G` and any field `K`, the family of all monoid homomorphisms `G →* K` is
    `K`-linearly independent as functions `G → K`. -/
theorem dedekind_characters_linear_independent (G K : Type*) [Monoid G] [Field K] :
    LinearIndependent K (fun χ : G →* K => (χ : G → K)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hcomb χ hχ
  have hsum : ∀ g : G, ∑ ψ ∈ s, c ψ * ψ g = 0 := by
    intro g
    have hg := congrFun hcomb g
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hg
  exact dedekind_finset_aux s.card s c rfl hsum χ hχ

/-- **Artin / Dedekind Linear Independence of Field Embeddings**:
    Distinct ring homomorphisms `σ : K →+* L` between fields are `L`-linearly independent. -/
theorem dedekind_field_embeddings_independent (K L : Type*) [Field K] [Field L] :
    LinearIndependent L (fun σ : K →+* L => (σ : K → L)) := by
  have hmon : LinearIndependent L (fun χ : K →* L => (χ : K → L)) :=
    dedekind_characters_linear_independent K L
  have hinj : Function.Injective (fun σ : K →+* L => (σ : K →* L)) := by
    intro σ₁ σ₂ h
    ext x
    exact congrFun (congrArg DFunLike.coe h) x
  exact hmon.comp (fun σ : K →+* L => (σ : K →* L)) hinj

/-- **Jordan-Holder Composition Series Theorem (1869/1889)**:
    In every `JordanHolderLattice X`, any two composition series `s₁, s₂ : CompositionSeries X`
    sharing the same head and last elements are equivalent (`s₁.Equivalent s₂`, i.e., identical
    length and matching isomorphic composition factors up to permutation). -/
theorem jordan_holder_composition_series {X : Type*} [Lattice X] [JordanHolderLattice X]
    (s₁ s₂ : CompositionSeries X) (hhead : s₁.head = s₂.head) (hlast : s₁.last = s₂.last) :
    s₁.Equivalent s₂ ∧ s₁.length = s₂.length := by
  have heq : s₁.Equivalent s₂ := CompositionSeries.jordan_holder s₁ s₂ hhead hlast
  exact ⟨heq, heq.length_eq⟩

end JordanHolderDedekind
