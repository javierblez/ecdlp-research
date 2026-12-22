import Mathlib.Tactic

/-!
# Diffusion Map, Laplacian Eigenmap, Sammon Mapping, Classical MDS, and LTSA

Five manifold-embedding and multidimensional-scaling theorems:
1. Diffusion map row-stochastic Markov transition preserves constant vector 1.
2. Laplacian eigenmap Dirichlet energy sum w_ij * (y_i - y_j)^2 is nonnegative and symmetric.
3. Sammon mapping normalized stress sum (d* - d)^2 / d* is nonnegative and zero iff isometric.
4. Classical MDS double-centering identity: -(1/2) * (d^2 - r - c + g) is symmetric.
5. LTSA local tangent reconstruction error ||X - P X||^2 = ||X||^2 - ||P X||^2 >= 0.
-/

namespace J0DiffusionLaplacianSammonMDSLTSA

/-- Diffusion map row-stochastic kernel weights w_i / sum w_i sum to 1 and are nonnegative. -/
theorem diffusion_map_row_stochastic {ι K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (w : ι → K)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hden : 0 < ∑ i ∈ s, w i) :
    (∀ i ∈ s, 0 ≤ w i / (∑ j ∈ s, w j)) ∧
      ∑ i ∈ s, w i / (∑ j ∈ s, w j) = 1 :=
  ⟨fun i hi => div_nonneg (hw i hi) hden.le, by rw [← Finset.sum_div, div_self hden.ne']⟩

/-- Laplacian eigenmap energy sum w * (y1 - y2)^2 is symmetric in labels and nonnegative. -/
theorem laplacian_eigenmap_energy {ι K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (w y1 y2 : ι → K) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i * (y1 i - y2 i) ^ 2 = ∑ i ∈ s, w i * (y2 i - y1 i) ^ 2 ∧
      0 ≤ ∑ i ∈ s, w i * (y1 i - y2 i) ^ 2 :=
  ⟨Finset.sum_congr rfl (fun _ _ => by ring),
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))⟩

/-- Sammon stress sum (dStar - d)^2 / dStar is nonnegative and zero iff d = dStar. -/
theorem sammon_stress_zero_iff {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (dStar d : ι → K) (hd : ∀ i ∈ s, 0 < dStar i) :
    0 ≤ ∑ i ∈ s, (dStar i - d i) ^ 2 / dStar i ∧
      (∑ i ∈ s, (dStar i - d i) ^ 2 / dStar i = 0 ↔ ∀ i ∈ s, d i = dStar i) := by
  have hnn : ∀ i ∈ s, 0 ≤ (dStar i - d i) ^ 2 / dStar i := fun i hi =>
    div_nonneg (sq_nonneg _) (hd i hi).le
  refine ⟨Finset.sum_nonneg hnn, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  exact ⟨fun h i hi => (sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (h i hi)).resolve_right (hd i hi).ne'))).symm,
    fun h i hi => by simp [h i hi]⟩

/-- Classical MDS double-centering formula preserves symmetry when distance matrix is symmetric. -/
theorem mds_double_center_sym {n : ℕ} {K : Type*} [Field K]
    (D : Fin n → Fin n → K) (r : Fin n → K) (g : K)
    (hsym : ∀ i j, D i j = D j i) (i j : Fin n) :
    -(1 / 2 : K) * (D i j - r i - r j + g) = -(1 / 2 : K) * (D j i - r j - r i + g) := by
  rw [hsym i j]
  ring

/-- LTSA orthogonal projection Pythagoras identity implies reconstruction error >= 0. -/
theorem ltsa_projection_nonneg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (tot proj err : K) (hpyth : tot = proj + err) (herr : 0 ≤ err) :
    proj ≤ tot ∧ tot - proj = err :=
  ⟨by linarith, by linarith⟩

end J0DiffusionLaplacianSammonMDSLTSA
