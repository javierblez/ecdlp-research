import Mathlib

/-!
# Riesz-Frechet Representation Theorem (1907) & Hilbert Orthogonal Projection Theorem

Standalone Lean 4 + Mathlib formalization with zero sorry/axioms:
1. `riesz_frechet_representation`: For every Hilbert space `E` over `𝕜` (`ℝ` or `ℂ`) and every
   continuous linear functional `f : E →L[𝕜] 𝕜`, there exists a UNIQUE vector `y : E` such that
   `(∀ x : E, f x = inner 𝕜 y x) ∧ ‖y‖ = ‖f‖`.
2. `hilbert_orthogonal_projection`: For every complete subspace `K : Submodule 𝕜 E` and every
   vector `x : E`, there exists a UNIQUE `p ∈ K` satisfying best approximation
   `(∀ k ∈ K, ‖x - p‖ ≤ ‖x - k‖)`, orthogonality `(∀ k ∈ K, inner 𝕜 (x - p) k = 0)`,
   and the exact Pythagorean decomposition `‖x‖^2 = ‖p‖^2 + ‖x - p‖^2`.
3. `parallelogram_and_cauchy_schwarz`: In every inner product space over `𝕜`, the parallelogram law
   `‖x + y‖^2 + ‖x - y‖^2 = 2 * (‖x‖^2 + ‖y‖^2)` and Cauchy-Schwarz `‖inner 𝕜 x y‖ ≤ ‖x‖ * ‖y‖` hold.
-/

namespace RieszHilbertProjection

open scoped RealInnerProductSpace

/-- **Riesz-Frechet Representation Theorem (1907)**:
    Every continuous linear functional `f : E →L[𝕜] 𝕜` on a Hilbert space `E` is represented by
    a UNIQUE vector `y : E` (`∀ x, f x = inner 𝕜 y x`) which is norm-preserving (`‖y‖ = ‖f‖`). -/
theorem riesz_frechet_representation {𝕜 : Type*} {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (f : E →L[𝕜] 𝕜) :
    ∃! y : E, (∀ x : E, f x = inner 𝕜 y x) ∧ ‖y‖ = ‖f‖ := by
  let y : E := (InnerProductSpace.toDual 𝕜 E).symm f
  have hy_rep : ∀ x : E, f x = inner 𝕜 y x := by
    intro x
    have h := (InnerProductSpace.toDual 𝕜 E).apply_symm_apply f
    calc
      f x = ((InnerProductSpace.toDual 𝕜 E) y) x := by rw [h]
      _ = inner 𝕜 y x := rfl
  have hy_norm : ‖y‖ = ‖f‖ := by
    simpa only [y] using (InnerProductSpace.toDual 𝕜 E).symm.norm_map f
  refine ⟨y, ⟨hy_rep, hy_norm⟩, ?_⟩
  intro z ⟨hz_rep, _⟩
  have hzero : inner 𝕜 (z - y) (z - y) = (0 : 𝕜) := by
    rw [inner_sub_left, ← hz_rep (z - y), ← hy_rep (z - y), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- **Hilbert Orthogonal Projection & Best Approximation Theorem**:
    For every complete subspace `K : Submodule 𝕜 E` and every `x : E`, there exists a UNIQUE
    `p ∈ K` which is simultaneously the unique nearest point in `K` to `x`, characterized by
    orthogonality `∀ k ∈ K, inner 𝕜 (x - p) k = 0`, and satisfies the Pythagorean identity
    `‖x‖^2 = ‖p‖^2 + ‖x - p‖^2`. -/
theorem hilbert_orthogonal_projection {𝕜 : Type*} {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (K : Submodule 𝕜 E) [CompleteSpace K] (x : E) :
    ∃! p : E, p ∈ K ∧
      (∀ k ∈ K, inner 𝕜 (x - p) k = 0) ∧
      (∀ k ∈ K, ‖x - p‖ ≤ ‖x - k‖) ∧
      ‖x‖ ^ 2 = ‖p‖ ^ 2 + ‖x - p‖ ^ 2 := by
  let pK : K := K.orthogonalProjectionOnto x
  let p : E := (pK : E)
  have hp_mem : p ∈ K := pK.2
  have hp_orth : ∀ k ∈ K, inner 𝕜 (x - p) k = 0 := by
    intro k hk
    have hmem : x - p ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have h0 : inner 𝕜 k (x - p) = 0 := (Submodule.mem_orthogonal K (x - p)).mp hmem k hk
    rw [← inner_conj_symm, h0, map_zero]
  have hp_pyth_gen : ∀ k ∈ K, ‖x - k‖ ^ 2 = ‖x - p‖ ^ 2 + ‖p - k‖ ^ 2 := by
    intro k hk
    have hsub : x - k = (x - p) + (p - k) := by abel
    have hpk_mem : p - k ∈ K := K.sub_mem hp_mem hk
    have horth : inner 𝕜 (x - p) (p - k) = 0 := hp_orth (p - k) hpk_mem
    rw [hsub, norm_add_sq (𝕜 := 𝕜) (x - p) (p - k), horth, map_zero, mul_zero, add_zero]
  have hp_best : ∀ k ∈ K, ‖x - p‖ ≤ ‖x - k‖ := by
    intro k hk
    have hsq : ‖x - p‖ ^ 2 ≤ ‖x - k‖ ^ 2 := by
      rw [hp_pyth_gen k hk]
      linarith [sq_nonneg ‖p - k‖]
    nlinarith [norm_nonneg (x - p), norm_nonneg (x - k)]
  have hp_pyth : ‖x‖ ^ 2 = ‖p‖ ^ 2 + ‖x - p‖ ^ 2 := by
    have h0 := hp_pyth_gen 0 K.zero_mem
    simp only [sub_zero] at h0
    linarith
  refine ⟨p, ⟨hp_mem, hp_orth, hp_best, hp_pyth⟩, ?_⟩
  intro q ⟨hq_mem, _, hq_best, _⟩
  have hle1 : ‖x - q‖ ≤ ‖x - p‖ := hq_best p hp_mem
  have hsq : ‖x - q‖ ^ 2 = ‖x - p‖ ^ 2 + ‖p - q‖ ^ 2 := hp_pyth_gen q hq_mem
  have hsq_le : ‖x - q‖ ^ 2 ≤ ‖x - p‖ ^ 2 := by
    nlinarith [norm_nonneg (x - q), norm_nonneg (x - p)]
  have hdiff0 : ‖p - q‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖p - q‖]
  have hnorm0 : ‖p - q‖ = 0 := by nlinarith [norm_nonneg (p - q)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm

/-- **Parallelogram Law & Cauchy-Schwarz Inequality** in any inner product space over `𝕜`. -/
theorem parallelogram_and_cauchy_schwarz {𝕜 : Type*} {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (x y : E) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) ∧
    ‖inner 𝕜 x y‖ ≤ ‖x‖ * ‖y‖ := by
  refine ⟨?_, norm_inner_le_norm x y⟩
  have h := parallelogram_law_with_norm 𝕜 x y
  linarith [sq ‖x + y‖, sq ‖x - y‖, sq ‖x‖, sq ‖y‖]

end RieszHilbertProjection
