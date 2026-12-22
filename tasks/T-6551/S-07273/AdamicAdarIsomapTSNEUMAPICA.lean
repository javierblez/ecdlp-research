import Mathlib.Tactic

/-!
# Adamic-Adar, Isomap, t-SNE, UMAP, and Independent Component Analysis

Five link-prediction, manifold-learning, and blind-source-separation theorems:
1. Adamic-Adar monotonicity under neighbor insertion.
2. Isomap geodesic triangle inequality.
3. t-SNE symmetrized probability symmetry and bounds.
4. UMAP fuzzy union symmetry and bounds.
5. ICA whitening unit-variance identity.
-/

namespace AdamicAdarIsomapTSNEUMAPICA

theorem adamic_adar_mono {ι K : Type*} [DecidableEq ι] [CommRing K]
    [LinearOrder K] [IsStrictOrderedRing K] (s : Finset ι) (w : ι → K) (a : ι)
    (ha : a ∉ s) (hwa : 0 ≤ w a) :
    ∑ i ∈ s, w i ≤ ∑ i ∈ insert a s, w i := by
  rw [Finset.sum_insert ha]; linarith

theorem isomap_geodesic_bound {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (d_xy d_xz d_zy : K) (htri : d_xy ≤ d_xz + d_zy) :
    d_xy ≤ d_xz + d_zy ∧ d_xy - d_zy ≤ d_xz :=
  ⟨htri, by linarith⟩

theorem tsne_joint_prob {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p1 p2 n : K) (h10 : 0 ≤ p1) (h11 : p1 ≤ 1) (h20 : 0 ≤ p2) (h21 : p2 ≤ 1) (hn : 0 < n) :
    (p1 + p2) / (2 * n) = (p2 + p1) / (2 * n) ∧
      0 ≤ (p1 + p2) / (2 * n) ∧ (p1 + p2) / (2 * n) ≤ 1 / n := by
  have hd : 0 < 2 * n := by linarith
  refine ⟨by ring, div_nonneg (by linarith) hd.le, ?_⟩
  rw [div_le_div_iff₀ hd hn]; nlinarith

theorem umap_fuzzy_union {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : K) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let u (a b : K) := a + b - a * b
    u p q = u q p ∧ max p q ≤ u p q ∧ u p q ≤ 1 := by
  dsimp only
  exact ⟨by ring, max_le (by nlinarith) (by nlinarith), by nlinarith⟩

theorem ica_whiten_var {K : Type*} [Field K] (sd var : K)
    (hsd : sd ≠ 0) (hvar : var = sd ^ 2) :
    (1 / sd) ^ 2 * var = 1 := by
  rw [hvar]; field_simp [hsd]

end AdamicAdarIsomapTSNEUMAPICA
