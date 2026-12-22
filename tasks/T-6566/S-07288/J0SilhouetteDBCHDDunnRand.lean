import Mathlib.Tactic

/-!
# Silhouette Score, Davies-Bouldin, Calinski-Harabasz, Dunn Index, and Rand Index

Five clustering-validation metric theorems:
1. Silhouette score (b - a) / max a b lies in [-1, 1] for a, b >= 0 with max a b > 0.
2. Davies-Bouldin term (si + sj) / d_ij is symmetric, nonnegative, and decreases in separation d.
3. Calinski-Harabasz index (SSB / (k - 1)) / (SSW / (n - k)) is nonnegative and grows with SSB.
4. Dunn index min_sep / max_diam is nonnegative and improves when separation rises or diameter drops.
5. Rand index (tp + tn) / (tp + tn + fp + fn) lies in [0, 1] and equals 1 iff fp = fn = 0.
-/

namespace J0SilhouetteDBCHDDunnRand

/-- Silhouette coefficient (b - a) / max a b stays inside [-1, 1]. -/
theorem silhouette_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b : K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hmax : 0 < max a b) :
    -1 ≤ (b - a) / max a b ∧ (b - a) / max a b ≤ 1 := by
  have ham : a ≤ max a b := le_max_left a b
  have hbm : b ≤ max a b := le_max_right a b
  exact ⟨(le_div_iff₀ hmax).mpr (by linarith), (div_le_one hmax).mpr (by linarith)⟩

/-- Davies-Bouldin pairwise term (si + sj) / d is symmetric and strictly decreasing in d. -/
theorem davies_bouldin_sym_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (si sj d1 d2 : K) (hs : 0 < si + sj) (hd1 : 0 < d1) (hlt : d1 < d2) :
    (si + sj) / d1 = (sj + si) / d1 ∧ (si + sj) / d2 < (si + sj) / d1 :=
  ⟨by ring, div_lt_div_of_pos_left hs hd1 hlt⟩

/-- Calinski-Harabasz ratio (ssb / df1) / (ssw / df2) is nonnegative and monotone in ssb. -/
theorem calinski_harabasz_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ssb1 ssb2 ssw df1 df2 : K)
    (hb1 : 0 ≤ ssb1) (hle : ssb1 ≤ ssb2) (hw : 0 < ssw) (hd1 : 0 < df1) (hd2 : 0 < df2) :
    0 ≤ (ssb1 / df1) / (ssw / df2) ∧
      (ssb1 / df1) / (ssw / df2) ≤ (ssb2 / df1) / (ssw / df2) := by
  have hw' : 0 < ssw / df2 := div_pos hw hd2
  exact ⟨div_nonneg (div_nonneg hb1 hd1.le) hw'.le,
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hle hd1.le) hw'.le⟩

/-- Dunn index sep / diam increases when min separation rises and max diameter shrinks. -/
theorem dunn_index_monotone {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s1 s2 d1 d2 : K) (hs1 : 0 ≤ s1) (hs : s1 ≤ s2) (hd2 : 0 < d2) (hd : d2 ≤ d1) :
    s1 / d1 ≤ s2 / d2 := by
  have hd1 : 0 < d1 := by linarith
  calc s1 / d1 ≤ s2 / d1 := div_le_div_of_nonneg_right hs hd1.le
    _ ≤ s2 / d2 := div_le_div_of_nonneg_left (by linarith) hd2 hd

/-- Rand index (tp + tn) / (tp + tn + fp + fn) lies in [0, 1] and equals 1 iff fp = fn = 0. -/
theorem rand_index_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (tp tn fp fn : K) (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn)
    (hden : 0 < tp + tn + fp + fn) :
    let R := (tp + tn) / (tp + tn + fp + fn)
    0 ≤ R ∧ R ≤ 1 ∧ (R = 1 ↔ fp = 0 ∧ fn = 0) := by
  dsimp only
  refine ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith), ?_⟩
  rw [div_eq_one_iff_eq hden.ne']
  exact ⟨fun h => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => by linarith⟩

end J0SilhouetteDBCHDDunnRand
