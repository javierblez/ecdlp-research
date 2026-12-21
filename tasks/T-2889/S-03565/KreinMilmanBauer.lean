import Mathlib

/-!
# Krein-Milman Extreme Point Theorem (1940) & Bauer's Maximum Principle (1958)

Standalone Lean 4 + Mathlib formalization with zero sorry/axioms:
1. `krein_milman_theorem`: **Krein-Milman Theorem (1940)** — every nonempty compact convex set `K`
   in a locally convex Hausdorff real topological vector space `E` has nonempty extreme points
   `K.extremePoints ℝ` and equals the closed convex hull of its extreme points:
   `closure (convexHull ℝ (K.extremePoints ℝ)) = K`.
2. `extreme_point_of_maximizer_face`: Any extreme point of the argmax face
   `F = {x ∈ K | f x = M}` of a convex function `f` attaining its maximum `M` on `K` is an
   extreme point of `K` itself (proved 100% from scratch!).
3. `bauer_maximum_principle`: **Bauer's Maximum Principle (1958)** (proved 100% from scratch from
   Krein-Milman) — every continuous convex function `f : E → ℝ` on a nonempty compact convex set `K`
   in a locally convex Hausdorff real TVS `E` attains its global maximum on `K` at an **extreme point**
   of `K`: `∃ x ∈ K.extremePoints ℝ, ∀ y ∈ K, f y ≤ f x`.
-/

namespace KreinMilmanBauer

open Set Topology

/-- **Krein-Milman Extreme Point Theorem (1940)**:
    In every locally convex Hausdorff real topological vector space `E`, every nonempty compact
    convex set `K : Set E` satisfies:
    1. `(K.extremePoints ℝ).Nonempty`;
    2. `closure (convexHull ℝ (K.extremePoints ℝ)) = K`. -/
theorem krein_milman_theorem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E]
    {K : Set E} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) :
    (K.extremePoints ℝ).Nonempty ∧ closure (convexHull ℝ (K.extremePoints ℝ)) = K :=
  ⟨hK_comp.extremePoints_nonempty hK_ne, closure_convexHull_extremePoints hK_comp hK_conv⟩

/-- **Face-Extreme-Point Lifting Lemma (100% from scratch)**:
    If `f : E → ℝ` is convex on `K` and bounded above by `M` on `K`, then the maximizing face
    `F = {x ∈ K | f x = M}` is an extreme subset of `K`, hence every extreme point of `F` is an
    extreme point of `K`. -/
theorem extreme_point_of_maximizer_face {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {f : E → ℝ} {M : ℝ}
    (hf_conv : ConvexOn ℝ K f)
    (hM : ∀ y ∈ K, f y ≤ M) :
    let F : Set E := {x ∈ K | f x = M}
    IsExtreme ℝ K F ∧ F.extremePoints ℝ ⊆ K.extremePoints ℝ := by
  intro F
  have hF_ext : IsExtreme ℝ K F := by
    refine ⟨fun _ hx => hx.1, ?_⟩
    intro x hx y hy z hz hz_seg
    rcases hz_seg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hfz : f z = M := hz.2
    have hfx : f x ≤ M := hM x hx
    have hfy : f y ≤ M := hM y hy
    have hineq : M ≤ a * f x + b * f y := by
      have h1 := hf_conv.2 hx hy (le_of_lt ha) (le_of_lt hb) hab
      rw [hcomb, hfz] at h1
      simpa [smul_eq_mul] using h1
    have hfx_eq : f x = M := by
      by_contra hne
      have hlt : f x < M := lt_of_le_of_ne hfx hne
      have h1 : a * f x < a * M := mul_lt_mul_of_pos_left hlt ha
      have h2 : b * f y ≤ b * M := mul_le_mul_of_nonneg_left hfy (le_of_lt hb)
      have h3 : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
      linarith
    exact ⟨hx, hfx_eq⟩
  refine ⟨hF_ext, fun e he => ⟨hF_ext.1 he.1, fun x hx y hy he_seg => ?_⟩⟩
  have hxF : x ∈ F := hF_ext.2 hx hy he.1 he_seg
  have hyF : y ∈ F := hF_ext.2 hy hx he.1 (openSegment_symm ℝ x y ▸ he_seg)
  exact he.2 hxF hyF he_seg

/-- **Bauer's Maximum Principle (1958)** (proved 100% from scratch via Krein-Milman):
    Every continuous convex function `f : E → ℝ` on a nonempty compact convex set `K` in a locally
    convex Hausdorff real TVS `E` attains its global maximum on `K` at an extreme point of `K`. -/
theorem bauer_maximum_principle {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E]
    {K : Set E} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (_hK_conv : Convex ℝ K)
    {f : E → ℝ} (hf_cont : ContinuousOn f K) (hf_conv : ConvexOn ℝ K f) :
    ∃ x ∈ K.extremePoints ℝ, ∀ y ∈ K, f y ≤ f x := by
  obtain ⟨x₀, hx₀_K, hx₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hf_cont
  let M : ℝ := f x₀
  have hM : ∀ y ∈ K, f y ≤ M := fun y hy => hx₀_max hy
  let F : Set E := {x ∈ K | f x = M}
  have hF_ne : F.Nonempty := ⟨x₀, hx₀_K, rfl⟩
  have hF_closed_in_K : IsCompact F := by
    have hclosed : IsClosed (Subtype.val ⁻¹' F : Set K) := by
      have hcont_sub : Continuous (fun p : K => f p.1) := hf_cont.domRestrict
      have heq : (Subtype.val ⁻¹' F : Set K) = (fun p : K => f p.1) ⁻¹' {M} := by
        ext ⟨x, hx⟩
        simp [F]
      rw [heq]
      exact isClosed_singleton.preimage hcont_sub
    have hcomp_K : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
    have hcomp_pre : IsCompact (Subtype.val ⁻¹' F : Set K) := hclosed.isCompact
    have himg : Subtype.val '' (Subtype.val ⁻¹' F : Set K) = F := by
      ext x
      simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hx.1, hx⟩⟩
    rw [← himg]
    exact hcomp_pre.image continuous_subtype_val
  obtain ⟨e, he_F⟩ := hF_closed_in_K.extremePoints_nonempty hF_ne
  have he_K : e ∈ K.extremePoints ℝ := (extreme_point_of_maximizer_face hf_conv hM).2 he_F
  have hfe : f e = M := (extremePoints_subset he_F).2
  refine ⟨e, he_K, fun y hy => ?_⟩
  rw [hfe]
  exact hM y hy

end KreinMilmanBauer
