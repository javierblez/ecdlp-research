import Mathlib

/-!
# Knaster-Tarski Complete Lattice Fixed-Point Theorem (1955), Tychonoff Compactness (1930), & Urysohn's Lemma (1925)

Standalone Lean 4 + Mathlib formalization with zero sorry/axioms:
1. `knaster_tarski_complete_lattice_theorem`: Proved 100% from scratch for any monotone map
   `f : α → α` on a `CompleteLattice α`:
   - `lfp = sInf {x | f x ≤ x}` is the least fixed point of `f`;
   - `gfp = sSup {x | x ≤ f x}` is the greatest fixed point of `f`;
   - For EVERY subset `S ⊆ {x | f x = x}` of fixed points, `S` has both a least upper bound
     `u ∈ Fix(f)` and a greatest lower bound `v ∈ Fix(f)` inside `Fix(f)` (complete lattice structure).
2. `tychonoff_product_compactness`: For any index type `ι` and compact spaces `X i`, the arbitrary
   product space `∀ i : ι, X i` is compact, and the product of any family of compact subsets is compact.
3. `urysohn_separation_lemma`: In every normal topological space `X`, any two disjoint closed sets
   `C, D` are separated by a continuous `[0, 1]`-valued function `f : C(X, ℝ)` vanishing on `C` and
   identically `1` on `D`.
-/

namespace KnasterTarskiTychonoffUrysohn

/-! ### Section 1: Knaster-Tarski Complete Lattice Fixed-Point Theorem (1955) -/

/-- **Knaster-Tarski Complete Lattice Fixed-Point Theorem (1955)** (proved 100% from scratch):
    For any monotone map `f : α → α` on a complete lattice `α`:
    1. `lfp = sInf {x | f x ≤ x}` is the least fixed point of `f`.
    2. `gfp = sSup {x | x ≤ f x}` is the greatest fixed point of `f`.
    3. Every subset `S` of fixed points has both a supremum `u` and an infimum `v` inside the
       set of fixed points `Fix(f) = {x | f x = x}` (so `Fix(f)` is a nonempty complete lattice). -/
theorem knaster_tarski_complete_lattice_theorem {α : Type*} [CompleteLattice α]
    (f : α → α) (hf : Monotone f) :
    let Fix : Set α := {x | f x = x}
    let lfp : α := sInf {x | f x ≤ x}
    let gfp : α := sSup {x | x ≤ f x}
    (lfp ∈ Fix ∧ ∀ y ∈ Fix, lfp ≤ y) ∧
    (gfp ∈ Fix ∧ ∀ y ∈ Fix, y ≤ gfp) ∧
    (∀ S : Set α, S ⊆ Fix →
      (∃ u ∈ Fix, (∀ s ∈ S, s ≤ u) ∧ ∀ z ∈ Fix, (∀ s ∈ S, s ≤ z) → u ≤ z) ∧
      (∃ v ∈ Fix, (∀ s ∈ S, v ≤ s) ∧ ∀ z ∈ Fix, (∀ s ∈ S, z ≤ s) → z ≤ v)) := by
  intro Fix lfp gfp
  -- 1. Least fixed point lfp = sInf {x | f x ≤ x}
  have hlfp_pre : f lfp ≤ lfp := by
    refine le_sInf fun x hx => ?_
    exact le_trans (hf (sInf_le hx)) hx
  have hlfp_post : lfp ≤ f lfp := sInf_le (hf hlfp_pre)
  have hlfp_fix : lfp ∈ Fix := le_antisymm hlfp_pre hlfp_post
  have hlfp_least : ∀ y ∈ Fix, lfp ≤ y := fun y hy => sInf_le (le_of_eq hy)
  -- 2. Greatest fixed point gfp = sSup {x | x ≤ f x}
  have hgfp_post : gfp ≤ f gfp := by
    refine sSup_le fun x hx => ?_
    exact le_trans hx (hf (le_sSup hx))
  have hgfp_pre : f gfp ≤ gfp := le_sSup (hf hgfp_post)
  have hgfp_fix : gfp ∈ Fix := le_antisymm hgfp_pre hgfp_post
  have hgfp_greatest : ∀ y ∈ Fix, y ≤ gfp := fun y hy => le_sSup (le_of_eq hy.symm)
  -- 3. Complete lattice structure on Fix(f): LUB and GLB inside Fix(f) for every S ⊆ Fix(f)
  refine ⟨⟨hlfp_fix, hlfp_least⟩, ⟨hgfp_fix, hgfp_greatest⟩, fun S hS => ⟨?_, ?_⟩⟩
  · -- Supremum of S in Fix(f): u = sInf {z | f z ≤ z ∧ ∀ s ∈ S, s ≤ z}
    let U : Set α := {z | f z ≤ z ∧ ∀ s ∈ S, s ≤ z}
    let u : α := sInf U
    have hu_ub : ∀ s ∈ S, s ≤ u := fun s hs => le_sInf fun z hz => hz.2 s hs
    have hu_pre : f u ≤ u := by
      refine le_sInf fun z hz => ?_
      exact le_trans (hf (sInf_le hz)) hz.1
    have hfu_ub : ∀ s ∈ S, s ≤ f u := fun s hs => by
      have hfix : f s = s := hS hs
      rw [← hfix]
      exact hf (hu_ub s hs)
    have hfu_mem : f u ∈ U := ⟨hf hu_pre, hfu_ub⟩
    have hu_post : u ≤ f u := sInf_le hfu_mem
    have hu_fix : u ∈ Fix := le_antisymm hu_pre hu_post
    refine ⟨u, hu_fix, hu_ub, fun z hz_fix hz_ub => ?_⟩
    exact sInf_le ⟨le_of_eq hz_fix, hz_ub⟩
  · -- Infimum of S in Fix(f): v = sSup {z | z ≤ f z ∧ ∀ s ∈ S, z ≤ s}
    let L : Set α := {z | z ≤ f z ∧ ∀ s ∈ S, z ≤ s}
    let v : α := sSup L
    have hv_lb : ∀ s ∈ S, v ≤ s := fun s hs => sSup_le fun z hz => hz.2 s hs
    have hv_post : v ≤ f v := by
      refine sSup_le fun z hz => ?_
      exact le_trans hz.1 (hf (le_sSup hz))
    have hfv_lb : ∀ s ∈ S, f v ≤ s := fun s hs => by
      have hfix : f s = s := hS hs
      rw [← hfix]
      exact hf (hv_lb s hs)
    have hfv_mem : f v ∈ L := ⟨hf hv_post, hfv_lb⟩
    have hv_pre : f v ≤ v := le_sSup hfv_mem
    have hv_fix : v ∈ Fix := le_antisymm hv_pre hv_post
    refine ⟨v, hv_fix, hv_lb, fun z hz_fix hz_lb => ?_⟩
    exact le_sSup ⟨le_of_eq hz_fix.symm, hz_lb⟩

/-! ### Section 2: Tychonoff's Product Compactness Theorem (1930) -/

/-- **Tychonoff's Compactness Theorem (1930)**:
    Any arbitrary product of compact topological spaces is compact, and any product
    `Set.pi Set.univ s` of compact subsets `s i ⊆ X i` is compact in the product topology. -/
theorem tychonoff_product_compactness {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] :
    CompactSpace (∀ i : ι, X i) ∧
    ∀ (s : ∀ i : ι, Set (X i)), (∀ i, IsCompact (s i)) →
      IsCompact (Set.pi Set.univ s) :=
  ⟨Pi.compactSpace, fun _ hs => isCompact_univ_pi hs⟩

/-! ### Section 3: Urysohn's Separation Lemma (1925) -/

/-- **Urysohn's Separation Lemma (1925)**:
    In every normal topological space `X`, any two disjoint closed sets `C, D` can be separated
    by a continuous function `f : C(X, ℝ)` taking values in `[0, 1]` with `f = 0` on `C` and
    `f = 1` on `D`. -/
theorem urysohn_separation_lemma {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (C D : Set X) (hC : IsClosed C) (hD : IsClosed D) (hdisj : Disjoint C D) :
    ∃ f : C(X, ℝ),
      (∀ x : X, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ C, f x = 0) ∧
      (∀ x ∈ D, f x = 1) := by
  obtain ⟨f, hfC, hfD, hfIcc⟩ := exists_continuous_zero_one_of_isClosed hC hD hdisj
  exact ⟨f, hfIcc, fun x hx => hfC hx, fun x hx => hfD hx⟩

end KnasterTarskiTychonoffUrysohn
