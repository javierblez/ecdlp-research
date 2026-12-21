import Mathlib

/-!
# Conic Farkas Lemma (1902), Geometric Hahn-Banach Strict Separation, & Tietze Extension Theorem (1915)

Standalone Lean 4 + Mathlib formalization with zero sorry/axioms:
1. `farkas_closed_cone_duality`: **Conic Farkas Alternative Theorem (1902)** proved from scratch
   in any real normed vector space `E` via Geometric Hahn-Banach separation:
   for any nonempty closed convex cone `K : ConvexCone ℝ E` and any `b : E`,
   `b ∈ K` iff there does NOT exist a continuous linear functional `f : E →L[ℝ] ℝ` with
   `(∀ y ∈ K, 0 ≤ f y) ∧ f b < 0` (exact mutually exclusive & exhaustive alternative).
2. `geometric_hahn_banach_compact_closed_separation`: Any disjoint compact convex set `K` and
   closed convex set `C` in a real normed space `E` are strictly separated by a continuous linear
   functional `f : E →L[ℝ] ℝ` and scalars `u < v`.
3. `tietze_extension_theorem`: **Tietze Extension Theorem (1915)** — every continuous real-valued
   function on a closed subset `s` of a normal topological space `X` extends to a global continuous
   function on `X`, preserving `[a, b]` bounds whenever `f` is bounded in `[a, b]`.
-/

namespace TietzeHyperplaneSeparation

/-- **Conic Farkas Alternative Theorem (1902)** (proved from scratch via Geometric Hahn-Banach):
    For any nonempty closed convex cone `K : ConvexCone ℝ E` in a real normed space `E` and any
    vector `b : E`, **exactly one** of the following holds:
    - Primal feasibility: `b ∈ K`, OR
    - Dual certificate: `∃ f : E →L[ℝ] ℝ, (∀ y ∈ K, 0 ≤ f y) ∧ f b < 0`. -/
theorem farkas_closed_cone_duality {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ConvexCone ℝ E) (hne : (K : Set E).Nonempty) (hclosed : IsClosed (K : Set E)) (b : E) :
    (b ∈ K ↔ ¬ ∃ f : E →L[ℝ] ℝ, (∀ y ∈ K, 0 ≤ f y) ∧ f b < 0) ∧
    (b ∈ K ∨ ∃ f : E →L[ℝ] ℝ, (∀ y ∈ K, 0 ≤ f y) ∧ f b < 0) := by
  have hnot_both : b ∈ K → ¬ ∃ f : E →L[ℝ] ℝ, (∀ y ∈ K, 0 ≤ f y) ∧ f b < 0 := by
    rintro hb ⟨f, hfK, hfb⟩
    linarith [hfK b hb]
  have hor : b ∈ K ∨ ∃ f : E →L[ℝ] ℝ, (∀ y ∈ K, 0 ≤ f y) ∧ f b < 0 := by
    by_cases hb : b ∈ K
    · exact Or.inl hb
    · right
      obtain ⟨f, u, hfb, hfK⟩ := geometric_hahn_banach_point_closed K.convex hclosed hb
      -- First prove ∀ y ∈ K, 0 ≤ f y by positive cone scaling
      have hfK_nonneg : ∀ y ∈ K, 0 ≤ f y := by
        intro y hy
        by_contra hneg
        push Not at hneg
        have hneg_pos : 0 < -f y := by linarith
        let t : ℝ := (|u| + 1) / (-f y)
        have ht_pos : 0 < t := div_pos (by linarith [abs_nonneg u]) hneg_pos
        have hty_mem : t • y ∈ K := K.smul_mem ht_pos hy
        have hty_gt : u < f (t • y) := hfK (t • y) hty_mem
        rw [map_smul, smul_eq_mul] at hty_gt
        have hcalc : t * f y = -(|u| + 1) := by
          dsimp only [t]
          have hfy_ne : f y ≠ 0 := ne_of_lt hneg
          field_simp [hfy_ne]
        rw [hcalc] at hty_gt
        have hu_le : -|u| ≤ u := neg_abs_le u
        linarith
      -- Next prove u ≤ 0 using any y₀ ∈ K scaled by arbitrarily small ε > 0
      have hu_le_zero : u ≤ 0 := by
        by_contra hu_pos
        push Not at hu_pos
        obtain ⟨y₀, hy₀⟩ := hne
        have hfy0 : 0 ≤ f y₀ := hfK_nonneg y₀ hy₀
        let eps : ℝ := u / (f y₀ + 1)
        have heps_pos : 0 < eps := div_pos hu_pos (by linarith)
        have heps_mem : eps • y₀ ∈ K := K.smul_mem heps_pos hy₀
        have heps_gt : u < f (eps • y₀) := hfK (eps • y₀) heps_mem
        rw [map_smul, smul_eq_mul] at heps_gt
        have hprod_lt : eps * f y₀ < u := by
          dsimp only [eps]
          have hden_pos : 0 < f y₀ + 1 := by linarith
          rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
          nlinarith
        linarith
      exact ⟨f, hfK_nonneg, lt_of_lt_of_le hfb hu_le_zero⟩
  refine ⟨⟨hnot_both, fun hnot => ?_⟩, hor⟩
  rcases hor with hb | hdual
  · exact hb
  · exact (hnot hdual).elim

/-- **Geometric Hahn-Banach Strict Separation (Compact vs Closed Convex)**:
    In any real normed space `E`, disjoint closed convex `C` and compact convex `K` are strictly
    separated by a continuous linear functional `f : E →L[ℝ] ℝ` (`∀ x ∈ C, f x < u` and
    `∀ y ∈ K, v < f y` with `u < v`). -/
theorem geometric_hahn_banach_compact_closed_separation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C K : Set E) (hC_conv : Convex ℝ C) (hC_closed : IsClosed C)
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hdisj : Disjoint C K) :
    ∃ (f : E →L[ℝ] ℝ) (u v : ℝ), u < v ∧ (∀ x ∈ C, f x < u) ∧ (∀ y ∈ K, v < f y) := by
  obtain ⟨f, u, v, hC, huv, hK⟩ :=
    geometric_hahn_banach_closed_compact hC_conv hC_closed hK_conv hK_comp hdisj
  exact ⟨f, u, v, huv, hC, hK⟩

/-- **Tietze Extension Theorem (1915)**:
    For every closed subset `s` of a normal topological space `X`:
    1. Every `f : C(s, ℝ)` extends to a global continuous function `g : C(X, ℝ)` with `g|_{s} = f`.
    2. If `f` takes values in `[a, b]` (`a ≤ b`), `g` also takes values in `[a, b]`. -/
theorem tietze_extension_theorem {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (s : Set X) (hs : IsClosed s) :
    (∀ f : C(s, ℝ), ∃ g : C(X, ℝ), ∀ x : s, g x = f x) ∧
    (∀ (a b : ℝ), a ≤ b → ∀ f : C(s, ℝ), (∀ x : s, f x ∈ Set.Icc a b) →
      ∃ g : C(X, ℝ), (∀ x : s, g x = f x) ∧ (∀ x : X, g x ∈ Set.Icc a b)) := by
  refine ⟨fun f => ?_, fun a b hab f hfab => ?_⟩
  · obtain ⟨g, hg⟩ := f.exists_restrict_eq hs
    exact ⟨g, fun x => congrFun (congrArg DFunLike.coe hg) x⟩
  · obtain ⟨g₀, hg₀⟩ := f.exists_restrict_eq hs
    let g : C(X, ℝ) :=
      ⟨fun x => max a (min b (g₀ x)), continuous_const.max (continuous_const.min g₀.continuous)⟩
    refine ⟨g, fun x => ?_, fun x => ?_⟩
    · have hfx : g₀ x = f x := congrFun (congrArg DFunLike.coe hg₀) x
      have hmem := hfab x
      dsimp only [g, ContinuousMap.coe_mk]
      rw [hfx, min_eq_right hmem.2, max_eq_right hmem.1]
    · dsimp only [g, ContinuousMap.coe_mk]
      exact ⟨le_max_left a _, max_le hab (min_le_left b _)⟩

end TietzeHyperplaneSeparation
