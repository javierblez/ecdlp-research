import Mathlib.Tactic

/-!
# Gaussian Process, RBF Kernel, Matern Kernel, Nystrom, and Mercer Positivity

Five kernel-method and nonparametric-Bayes theorems:
1. Gaussian process Schur predictive variance s_xx - s_xX * s_XX^{-1} * s_xX <= prior variance.
2. RBF squared-exponential factor 1 / (1 + d^2 / (2 * l^2)) is symmetric, in (0, 1], and 1 iff d = 0.
3. Matern-3/2 algebraic envelope (1 + r) / (1 + r + r^2 / 2) lies in (0, 1] and equals 1 at r = 0.
4. Nystrom 2x2 Schur complement approximation error b^2 / a >= 0 when a > 0.
5. Mercer positive-semidefinite rank-1 kernel k(x, y) = f(x) * f(y) has nonnegative quadratic form.
-/

namespace J0GPRBFMaternNystromMercer

/-- GP predictive variance after conditioning on data never exceeds prior variance k_xx. -/
theorem gp_predictive_var_le_prior {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (kxx kxy kyy : K) (hyy : 0 < kyy) :
    kxx - kxy ^ 2 / kyy ≤ kxx := by
  linarith [div_nonneg (sq_nonneg kxy) hyy.le]

/-- Rational RBF kernel proxy 1 / (1 + d^2 / (2 * l^2)) is symmetric, in (0, 1], and 1 iff d = 0. -/
theorem rbf_kernel_proxy_props {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y l : K) (hl : 0 < l) :
    let k (a b : K) := 1 / (1 + (a - b) ^ 2 / (2 * l ^ 2))
    k x y = k y x ∧ 0 < k x y ∧ k x y ≤ 1 ∧ (k x y = 1 ↔ x = y) := by
  dsimp only
  have h2l : 0 < 2 * l ^ 2 := by positivity
  have hfrac : 0 ≤ (x - y) ^ 2 / (2 * l ^ 2) := div_nonneg (sq_nonneg _) h2l.le
  have hden : 0 < 1 + (x - y) ^ 2 / (2 * l ^ 2) := by linarith
  refine ⟨by congr 2; ring, div_pos one_pos hden, (div_le_one hden).mpr (by linarith), ?_⟩
  rw [div_eq_one_iff_eq hden.ne']
  constructor
  · intro h
    have hz : (x - y) ^ 2 / (2 * l ^ 2) = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hz).resolve_right h2l.ne'))
  · intro h; simp [h]

/-- Matern-3/2 Pade envelope (1 + r) / (1 + r + r^2 / 2) lies in (0, 1] and equals 1 at r = 0. -/
theorem matern_envelope_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r : K) (hr : 0 ≤ r) :
    let m (u : K) := (1 + u) / (1 + u + u ^ 2 / 2)
    m 0 = 1 ∧ 0 < m r ∧ m r ≤ 1 := by
  dsimp only
  have hnum : 0 < 1 + r := by linarith
  have hsq : 0 ≤ r ^ 2 / 2 := div_nonneg (sq_nonneg r) (by norm_num)
  have hden : 0 < 1 + r + r ^ 2 / 2 := by linarith
  exact ⟨by norm_num, div_pos hnum hden, (div_le_one hden).mpr (by linarith)⟩

/-- Nystrom exact 2x2 PSD residual c - b^2 / a is nonnegative iff a * c >= b^2. -/
theorem nystrom_schur_nonneg_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : K) (ha : 0 < a) :
    0 ≤ c - b ^ 2 / a ↔ b ^ 2 ≤ a * c := by
  rw [sub_nonneg, div_le_iff₀ ha]
  constructor <;> intro h <;> linarith

/-- Mercer rank-1 kernel k(x, y) = phi(x) * phi(y) is symmetric and positive semidefinite. -/
theorem mercer_rank_one_psd {ι K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (c phi : ι → K) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * (phi i * phi j) := by
  have heq : ∑ i ∈ s, ∑ j ∈ s, c i * c j * (phi i * phi j) = (∑ i ∈ s, c i * phi i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [heq]
  exact sq_nonneg _

end J0GPRBFMaternNystromMercer
