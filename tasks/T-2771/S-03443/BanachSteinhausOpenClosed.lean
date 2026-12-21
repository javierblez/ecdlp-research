import Mathlib

/-!
# Three Pillars of Functional Analysis: Banach-Steinhaus (1927), Open Mapping (1929), & Closed Graph (1932)

Standalone Lean 4 + Mathlib formalization with zero sorry/axioms:
1. `banach_steinhaus_uniform_boundedness`: **Banach-Steinhaus Uniform Boundedness Principle (1927)** —
   if `E` is a Banach space and a family `g : ι → E →L[𝕜] F` of continuous linear maps is pointwise
   bounded (`∀ x, ∃ C, ∀ i, ‖g i x‖ ≤ C`), then it is uniformly operator-norm bounded
   (`∃ C, ∀ i, ‖g i‖ ≤ C`).
2. `banach_open_mapping_and_bounded_inverse`: **Open Mapping Theorem & Bounded Inverse Theorem (1929)** —
   every continuous surjective linear map `f : E →L[𝕜] F` between Banach spaces is an open map,
   and every continuous bijective linear map between Banach spaces has a continuous linear inverse
   (`ContinuousLinearEquiv`).
3. `closed_graph_theorem`: **Closed Graph Theorem (1932)** —
   a linear map `f : E →ₗ[𝕜] F` between Banach spaces is continuous iff its graph
   `{(x, f x) | x : E} ⊆ E × F` is closed.
-/

namespace BanachSteinhausOpenClosed

/-- **Banach-Steinhaus Uniform Boundedness Principle (1927)**:
    Every pointwise-bounded family of continuous linear operators from a Banach space `E` to a
    normed space `F` is uniformly bounded in operator norm. -/
theorem banach_steinhaus_uniform_boundedness {𝕜 E F ι : Type*}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (g : ι → E →L[𝕜] F)
    (hpt : ∀ x : E, ∃ C : ℝ, ∀ i : ι, ‖g i x‖ ≤ C) :
    ∃ C : ℝ, ∀ i : ι, ‖g i‖ ≤ C :=
  banach_steinhaus hpt

/-- **Banach-Schauder Open Mapping & Bounded Inverse Theorem (1929)**:
    For Banach spaces `E, F` over a nontrivially normed complete field `𝕜`:
    1. Every surjective `f : E →L[𝕜] F` is an open map (`IsOpenMap f`).
    2. Every bijective `f : E →L[𝕜] F` admits a continuous linear inverse `e : E ≃L[𝕜] F` with
       `∀ x, e x = f x` (equivalently `Continuous f.equivOfBijective.symm`). -/
theorem banach_open_mapping_and_bounded_inverse {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] :
    (∀ f : E →L[𝕜] F, Function.Surjective f → IsOpenMap f) ∧
    (∀ f : E →L[𝕜] F, Function.Bijective f →
      ∃ e : E ≃L[𝕜] F, (∀ x : E, e x = f x) ∧ (∀ y : F, f (e.symm y) = y)) := by
  refine ⟨fun f hf => f.isOpenMap hf, fun f hf => ?_⟩
  let e : E ≃L[𝕜] F :=
    ContinuousLinearEquiv.ofBijective f (LinearMap.ker_eq_bot.mpr hf.1) (LinearMap.range_eq_top.mpr hf.2)
  exact ⟨e, fun x => rfl, fun y => e.apply_symm_apply y⟩

/-- **Closed Graph Theorem (1932)**:
    A linear map `f : E →ₗ[𝕜] F` between Banach spaces over a complete nontrivially normed field `𝕜`
    is continuous if and only if its graph `{(p.1, p.2) | p.2 = f p.1}` is closed in `E × F`. -/
theorem closed_graph_theorem {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (f : E →ₗ[𝕜] F) :
    Continuous f ↔ IsClosed (f.graph : Set (E × F)) := by
  constructor
  · intro hcont
    change IsClosed {p : E × F | p.2 = f p.1}
    exact isClosed_eq continuous_snd (hcont.comp continuous_fst)
  · intro hclosed
    exact f.continuous_of_isClosed_graph hclosed

end BanachSteinhausOpenClosed
