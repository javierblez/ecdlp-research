import Mathlib.Tactic

/-!
# Gaussian Process, RBF Kernel, Matern Kernel, Nystrom, and Mercer Positivity

Five kernel-method and nonparametric-Bayes theorems:
1. GP predictive variance <= prior variance.
2. RBF kernel proxy symmetry, (0, 1] range, and 1 iff x = y.
3. Matern-3/2 Pade envelope bounds.
4. Nystrom 2x2 Schur complement nonnegativity iff.
5. Mercer rank-1 kernel positive semidefiniteness.
-/

namespace GPRBFMaternNystromMercer

theorem gp_var_le_prior {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (kxx kxy kyy : K) (hyy : 0 < kyy) :
    kxx - kxy ^ 2 / kyy ≤ kxx := by
  linarith [div_nonneg (sq_nonneg kxy) hyy.le]

theorem rbf_proxy_props {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y l : K) (hl : 0 < l) :
    let k (a b : K) := 1 / (1 + (a - b) ^ 2 / (2 * l ^ 2))
    k x y = k y x ∧ 0 < k x y ∧ k x y ≤ 1 ∧ (k x y = 1 ↔ x = y) := by
  dsimp only
  have h2l : 0 < 2 * l ^ 2 := by positivity
  have hfrac : 0 ≤ (x - y) ^ 2 / (2 * l ^ 2) := div_nonneg (sq_nonneg _) h2l.le
  have hden : 0 < 1 + (x - y) ^ 2 / (2 * l ^ 2) := by linarith
  refine ⟨by congr 2; ring, div_pos one_pos hden, (div_le_one hden).mpr (by linarith), ?_⟩
  rw [div_eq_one_iff_eq hden.ne']
  exact ⟨fun h => sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right h2l.ne')),
    fun h => by simp [h]⟩

theorem matern_pade_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r : K) (hr : 0 ≤ r) :
    let m (u : K) := (1 + u) / (1 + u + u ^ 2 / 2)
    m 0 = 1 ∧ 0 < m r ∧ m r ≤ 1 := by
  dsimp only
  have hden : 0 < 1 + r + r ^ 2 / 2 := by linarith [div_nonneg (sq_nonneg r) (by norm_num : (0 : K) ≤ 2)]
  exact ⟨by norm_num, div_pos (by linarith) hden,
    (div_le_one hden).mpr (by linarith [div_nonneg (sq_nonneg r) (by norm_num : (0 : K) ≤ 2)])⟩

theorem nystrom_schur_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : K) (ha : 0 < a) :
    0 ≤ c - b ^ 2 / a ↔ b ^ 2 ≤ a * c := by
  rw [sub_nonneg, div_le_iff₀ ha]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

theorem mercer_rank_one {ι K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (c phi : ι → K) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * (phi i * phi j) := by
  have heq : ∑ i ∈ s, ∑ j ∈ s, c i * c j * (phi i * phi j) = (∑ i ∈ s, c i * phi i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring))
  rw [heq]; exact sq_nonneg _

end GPRBFMaternNystromMercer
