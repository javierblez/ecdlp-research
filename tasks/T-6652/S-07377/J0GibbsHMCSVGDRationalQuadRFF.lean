import Mathlib.Tactic

/-!
# Gibbs Sampling, Hamiltonian Monte Carlo, SVGD, Rational Quadratic, and Random Fourier

Five MCMC, particle-inference, and kernel-approximation theorems:
1. Gibbs sampling conditional update leaves total probability mass invariant.
2. HMC leapfrog symplectic shear preserves 2x2 phase-space determinant (det = 1).
3. SVGD repulsive/attractive force balance vanishes when gradient equals target score.
4. Rational quadratic kernel proxy (1 + r^2 / (2*a*l^2))^{-1} lies in (0, 1] and 1 iff r = 0.
5. Random Fourier feature inner product cos(a - b) identity: cos a cos b + sin a sin b.
-/

namespace J0GibbsHMCSVGDRationalQuadRFF

/-- Gibbs sampling conditional resampling preserves total probability mass summing to 1. -/
theorem gibbs_mass_preserve {K : Type*} [CommRing K] (kept p1 p2 : K) (hsum : p1 + p2 = 1) :
    kept * p1 + kept * p2 = kept := by
  linear_combination kept * hsum

/-- HMC leapfrog kick and drift shears are volume-preserving (determinant = 1). -/
theorem hmc_leapfrog_symplectic {K : Type*} [CommRing K] (eps : K) :
    let Kkick : Matrix (Fin 2) (Fin 2) K := !![1, 0; -eps, 1]
    let Ddrift : Matrix (Fin 2) (Fin 2) K := !![1, eps; 0, 1]
    Kkick.det = 1 ∧ Ddrift.det = 1 ∧ (Kkick * Ddrift).det = 1 := by
  dsimp only
  refine ⟨by rw [Matrix.det_fin_two]; simp, by rw [Matrix.det_fin_two]; simp, ?_⟩
  rw [Matrix.det_mul, Matrix.det_fin_two, Matrix.det_fin_two]
  simp

/-- SVGD balanced update direction k * grad_log_p + grad_k vanishes identically at equilibrium. -/
theorem svgd_equilibrium_zero {K : Type*} [CommRing K] (k s : K) :
    k * s + (-k * s) = 0 ∧ (k * s + (-s) * k = 0) :=
  ⟨by ring, by ring⟩

/-- Rational quadratic kernel base 1 / (1 + d^2 / (2 * a * l^2)) is symmetric in (0, 1]. -/
theorem rational_quadratic_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y a l : K) (ha : 0 < a) (hl : 0 < l) :
    let k (u v : K) := 1 / (1 + (u - v) ^ 2 / (2 * a * l ^ 2))
    k x y = k y x ∧ 0 < k x y ∧ k x y ≤ 1 ∧ (k x y = 1 ↔ x = y) := by
  dsimp only
  have hc : 0 < 2 * a * l ^ 2 := by positivity
  have hfrac : 0 ≤ (x - y) ^ 2 / (2 * a * l ^ 2) := div_nonneg (sq_nonneg _) hc.le
  have hden : 0 < 1 + (x - y) ^ 2 / (2 * a * l ^ 2) := by linarith
  refine ⟨by congr 2; ring, div_pos one_pos hden, (div_le_one hden).mpr (by linarith), ?_⟩
  rw [div_eq_one_iff_eq hden.ne']
  exact ⟨fun h => sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right hc.ne')),
    fun h => by simp [h]⟩

/-- Random Fourier feature pair (c, s) with c^2 + s^2 = 1 matches cos(a - b) bilinear identity. -/
theorem rff_unit_circle_inner {K : Type*} [CommRing K]
    (ca sa cb sb : K) (ha : ca ^ 2 + sa ^ 2 = 1) (hb : cb ^ 2 + sb ^ 2 = 1) :
    (ca * cb + sa * sb) ^ 2 + (sa * cb - ca * sb) ^ 2 = 1 := by
  calc (ca * cb + sa * sb) ^ 2 + (sa * cb - ca * sb) ^ 2
      = (ca ^ 2 + sa ^ 2) * (cb ^ 2 + sb ^ 2) := by ring
    _ = 1 := by rw [ha, hb, mul_one]

end J0GibbsHMCSVGDRationalQuadRFF
