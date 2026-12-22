import Mathlib.Tactic

/-!
# Silhouette Score, Davies-Bouldin, Calinski-Harabasz, Dunn Index, and Rand Index

Five clustering-validation metric theorems:
1. Silhouette coefficient lies in [-1, 1].
2. Davies-Bouldin pairwise term is symmetric and decreasing in separation.
3. Calinski-Harabasz ratio is nonnegative and monotone in between-cluster SS.
4. Dunn index is monotone in separation and anti-monotone in diameter.
5. Rand index lies in [0, 1] and hits 1 iff fp = fn = 0.
-/

namespace SilhouetteDBCHDDunnRand

theorem silhouette_range {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b : K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hmax : 0 < max a b) :
    -1 ≤ (b - a) / max a b ∧ (b - a) / max a b ≤ 1 :=
  ⟨(le_div_iff₀ hmax).mpr (by linarith [le_max_left a b, le_max_right a b]),
    (div_le_one hmax).mpr (by linarith [le_max_left a b, le_max_right a b])⟩

theorem db_term_sym_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (si sj d1 d2 : K) (hs : 0 < si + sj) (hd1 : 0 < d1) (hlt : d1 < d2) :
    (si + sj) / d1 = (sj + si) / d1 ∧ (si + sj) / d2 < (si + sj) / d1 :=
  ⟨by ring, div_lt_div_of_pos_left hs hd1 hlt⟩

theorem ch_ratio_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ssb1 ssb2 ssw df1 df2 : K)
    (hb1 : 0 ≤ ssb1) (hle : ssb1 ≤ ssb2) (hw : 0 < ssw) (hd1 : 0 < df1) (hd2 : 0 < df2) :
    0 ≤ (ssb1 / df1) / (ssw / df2) ∧
      (ssb1 / df1) / (ssw / df2) ≤ (ssb2 / df1) / (ssw / df2) := by
  have hw' : 0 < ssw / df2 := div_pos hw hd2
  exact ⟨div_nonneg (div_nonneg hb1 hd1.le) hw'.le,
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hle hd1.le) hw'.le⟩

theorem dunn_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s1 s2 d1 d2 : K) (hs1 : 0 ≤ s1) (hs : s1 ≤ s2) (hd2 : 0 < d2) (hd : d2 ≤ d1) :
    s1 / d1 ≤ s2 / d2 := by
  calc s1 / d1 ≤ s2 / d1 := div_le_div_of_nonneg_right hs (by linarith)
    _ ≤ s2 / d2 := div_le_div_of_nonneg_left (by linarith) hd2 hd

theorem rand_range_one_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (tp tn fp fn : K) (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn)
    (hden : 0 < tp + tn + fp + fn) :
    let R := (tp + tn) / (tp + tn + fp + fn)
    0 ≤ R ∧ R ≤ 1 ∧ (R = 1 ↔ fp = 0 ∧ fn = 0) := by
  dsimp only
  refine ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith), ?_⟩
  rw [div_eq_one_iff_eq hden.ne']
  exact ⟨fun h => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => by linarith⟩

end SilhouetteDBCHDDunnRand
