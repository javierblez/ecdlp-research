import Mathlib.Tactic

/-!
# L-BFGS, GMRES, BiCGSTAB, LDL^T Factorization, and Multigrid

Five numerical linear algebra and iterative-solver theorems:
1. L-BFGS positive curvature s^T y > 0 ensures positive inverse-Hessian weight rho.
2. GMRES nested Krylov residual r1 <= r0 yields r1^2 <= r0^2 and r1/r0 <= 1.
3. BiCGSTAB optimal weight omega* = st / t2 minimizes ||s - omega * t||^2.
4. Symmetric 2x2 LDL^T factorization reconstructs every entry and determinant.
5. Two-grid multigrid cycle contracts error strictly when rho_s * rho_c < 1.
-/

namespace LBFGSGMRESBiCGSTABLDLTMultigrid

/-- Positive L-BFGS curvature guarantees positive secant factor rho = 1 / sy. -/
theorem lbfgs_secant_positive {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (sy : K) (hsy : 0 < sy) :
    let rho := 1 / sy
    0 < rho ∧ rho * sy = 1 ∧ 0 ≤ (1 - rho * sy) ^ 2 := by
  dsimp only
  refine ⟨div_pos one_pos hsy, by field_simp [hsy.ne'], sq_nonneg _⟩

/-- GMRES nested Krylov residual r1 <= r0 decreases squared norm and relative ratio. -/
theorem gmres_residual_monotone {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r0 r1 : K) (h1 : 0 ≤ r1) (h10 : r1 ≤ r0) (hr0 : 0 < r0) :
    r1 ^ 2 ≤ r0 ^ 2 ∧ r1 / r0 ≤ 1 := by
  exact ⟨by nlinarith, (div_le_one hr0).mpr h10⟩

/-- BiCGSTAB stabilization weight omega* = st / t2 minimizes s2 - 2*omega*st + omega^2*t2. -/
theorem bicgstab_omega_min {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s2 st t2 omega : K) (ht2 : 0 < t2) :
    let opt := st / t2
    s2 - 2 * opt * st + opt ^ 2 * t2 ≤ s2 - 2 * omega * st + omega ^ 2 * t2 := by
  dsimp only
  have hdiff :
      (s2 - 2 * omega * st + omega ^ 2 * t2) - (s2 - 2 * (st / t2) * st + (st / t2) ^ 2 * t2) =
      t2 * (omega - st / t2) ^ 2 := by
    field_simp [ht2.ne']
    ring
  linarith [mul_nonneg ht2.le (sq_nonneg (omega - st / t2))]

/-- Symmetric 2x2 LDL^T factorization reconstructs [[a, b], [b, c]] and determinant a*c - b^2. -/
theorem ldlt_two_by_two_exact {K : Type*} [Field K] (a b c : K) (ha : a ≠ 0) :
    let L : Matrix (Fin 2) (Fin 2) K := !![1, 0; b / a, 1]
    let D : Matrix (Fin 2) (Fin 2) K := !![a, 0; 0, c - b ^ 2 / a]
    (L * D * L.transpose) 0 0 = a ∧ (L * D * L.transpose) 0 1 = b ∧
    (L * D * L.transpose) 1 0 = b ∧ (L * D * L.transpose) 1 1 = c ∧
    D.det = a * c - b ^ 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    field_simp [ha]
  · simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    field_simp [ha]
  · simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    field_simp [ha]
    ring
  · rw [Matrix.det_fin_two]
    simp
    field_simp [ha]

/-- Two-grid multigrid cycle contracts error strictly when rho_s * rho_c < 1. -/
theorem multigrid_error_contraction {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (e0 e1 e2 rs rc : K)
    (he0 : 0 < e0) (hrc : 0 ≤ rc) (hprod : rs * rc < 1)
    (hs : e1 ≤ rs * e0) (hc : e2 ≤ rc * e1) :
    e2 ≤ (rs * rc) * e0 ∧ e2 < e0 := by
  have h1 : e2 ≤ (rs * rc) * e0 := by nlinarith
  exact ⟨h1, by nlinarith⟩

end LBFGSGMRESBiCGSTABLDLTMultigrid
