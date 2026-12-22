import Mathlib.Tactic

/-!
# DBSCAN, Spectral Clustering, Faure QMC, and Star Discrepancy

Five clustering, spectral-graph, and quasi-Monte-Carlo theorems:
1. DBSCAN symmetric epsilon-ball relation.
2. Spectral 2-cluster ratio-cut identity.
3. Faure base-3 first three points sum to 1 and average 1/3.
4. Star discrepancy of a single point lies in [1/2, 1].
5. Spectral Laplacian quadratic form nonnegativity for 2-node edge.
-/

namespace DBSCANSpectralFaureStarDisc

theorem dbscan_symm {α K : Type*} [LinearOrder K]
    (d : α → α → K) (hs : ∀ x y, d x y = d y x) (eps : K) (x y : α) :
    d x y ≤ eps ↔ d y x ≤ eps := by
  rw [hs]

theorem spectral_ratio_cut_id {K : Type*} [Field K] (cut n1 n2 : K) (h1 : n1 ≠ 0) (h2 : n2 ≠ 0) :
    cut / n1 + cut / n2 = cut * (n1 + n2) / (n1 * n2) := by
  field_simp [h1, h2]
  ring

theorem faure_base3_table :
    (0 : ℚ) + 1 / 3 + 2 / 3 = 1 ∧ ((0 : ℚ) + 1 / 3 + 2 / 3) / 3 = 1 / 3 := by
  norm_num

theorem star_disc_one_pt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : K) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 1 / 2 ≤ max x (1 - x) ∧ max x (1 - x) ≤ 1 := by
  constructor
  · rcases le_total x (1 - x) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · exact max_le h1 (by linarith)

theorem spectral_laplacian_psd_2node {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (w f1 f2 : K) (hw : 0 ≤ w) :
    0 ≤ w * (f1 - f2) ^ 2 :=
  mul_nonneg hw (sq_nonneg _)

end DBSCANSpectralFaureStarDisc
