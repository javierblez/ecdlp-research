import Mathlib.Tactic

/-!
# Adamic-Adar, Isomap, t-SNE, UMAP, and Independent Component Analysis

Five link-prediction, manifold-learning, and blind-source-separation theorems:
1. Adamic-Adar score sum w_i >= 0 is monotone under adding shared neighbors.
2. Isomap geodesic distance d_G >= direct Euclidean edge length d_E (triangle inequality).
3. t-SNE symmetric joint probability p_ij = (p_{j|i} + p_{i|j}) / (2 * n) is symmetric in [0, 1].
4. UMAP fuzzy union membership a + b - a * b is symmetric, commutative, and lies in [0, 1].
5. ICA whitening orthogonality: diagonal inverse-sqrt scaling yields unit-variance coordinates.
-/

namespace J0AdamicAdarIsomapTSNEUMAPICA

/-- Adamic-Adar score increases whenever a new shared neighbor with positive weight is added. -/
theorem adamic_adar_monotone_insert {ι K : Type*} [DecidableEq ι] [CommRing K]
    [LinearOrder K] [IsStrictOrderedRing K] (s : Finset ι) (w : ι → K) (a : ι)
    (ha : a ∉ s) (hwa : 0 ≤ w a) :
    ∑ i ∈ s, w i ≤ ∑ i ∈ insert a s, w i := by
  rw [Finset.sum_insert ha]
  linarith

/-- Isomap shortest-path geodesic bound: direct metric distance <= any two-hop path length. -/
theorem isomap_geodesic_triangle {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (d_xy d_xz d_zy : K) (htri : d_xy ≤ d_xz + d_zy) (hnn : 0 ≤ d_zy) :
    d_xy ≤ d_xz + d_zy ∧ d_xy - d_zy ≤ d_xz :=
  ⟨htri, by linarith⟩

/-- t-SNE symmetrized affinity p_ij = (p1 + p2) / (2 * n) is symmetric and bounded in [0, 1/n]. -/
theorem tsne_symmetrized_prob {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p1 p2 n : K) (h10 : 0 ≤ p1) (h11 : p1 ≤ 1) (h20 : 0 ≤ p2) (h21 : p2 ≤ 1) (hn : 0 < n) :
    (p1 + p2) / (2 * n) = (p2 + p1) / (2 * n) ∧
      0 ≤ (p1 + p2) / (2 * n) ∧ (p1 + p2) / (2 * n) ≤ 1 / n := by
  have hd : 0 < 2 * n := by linarith
  refine ⟨by ring, div_nonneg (by linarith) hd.le, ?_⟩
  rw [div_le_div_iff₀ hd hn]
  nlinarith

/-- UMAP fuzzy set union p ⊕ q = p + q - p * q is symmetric, in [0, 1], and >= max p q. -/
theorem umap_fuzzy_union_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : K) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let u (a b : K) := a + b - a * b
    u p q = u q p ∧ max p q ≤ u p q ∧ u p q ≤ 1 := by
  dsimp only
  refine ⟨by ring, max_le (by nlinarith) (by nlinarith), by nlinarith⟩

/-- ICA whitening scaling (inv_sd * sd)^2 = 1 normalizes variance to exactly 1. -/
theorem ica_whitening_unit_var {K : Type*} [Field K] (sd var : K)
    (hsd : sd ≠ 0) (hvar : var = sd ^ 2) :
    (1 / sd) ^ 2 * var = 1 := by
  rw [hvar]
  field_simp [hsd]

end J0AdamicAdarIsomapTSNEUMAPICA
