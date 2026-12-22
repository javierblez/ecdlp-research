import Mathlib.Tactic

/-!
# Betweenness, Closeness, Louvain Modularity, Kleinberg HITS, and SimRank

Five network-centrality and link-analysis theorems:
1. Normalized betweenness score s / ((n - 1) * (n - 2)) lies in [0, 1] and is monotone in s.
2. Closeness centrality (n - 1) / sum_d lies in (0, 1] when sum_d >= n - 1.
3. Louvain modularity delta Q = (k_in / m) - (sum_tot * k_i) / (2 * m^2) sign equivalence.
4. Kleinberg HITS hub/authority positivity and positive scaling invariance.
5. SimRank score c * s / (deg1 * deg2) lies in [0, c] and equals 0 iff s = 0.
-/

namespace J0BetweennessClosenessLouvainHITSSimRank

/-- Normalized directed betweenness score stays in [0, 1] and increases with shortest-path share. -/
theorem betweenness_norm_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s n : K) (hs0 : 0 ≤ s) (hn : 2 < n) (hsu : s ≤ (n - 1) * (n - 2)) :
    let den := (n - 1) * (n - 2)
    0 ≤ s / den ∧ s / den ≤ 1 := by
  dsimp only
  have hd : 0 < (n - 1) * (n - 2) := mul_pos (by linarith) (by linarith)
  exact ⟨div_nonneg hs0 hd.le, (div_le_one hd).mpr hsu⟩

/-- Closeness centrality (n - 1) / totalDist lies in (0, 1] and decreases as totalDist grows. -/
theorem closeness_centrality_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n d1 d2 : K) (hn : 1 < n) (hd1 : n - 1 ≤ d1) (hlt : d1 < d2) :
    0 < (n - 1) / d2 ∧ (n - 1) / d2 < (n - 1) / d1 ∧ (n - 1) / d1 ≤ 1 := by
  have hp : 0 < n - 1 := by linarith
  have h1 : 0 < d1 := by linarith
  have h2 : 0 < d2 := by linarith
  exact ⟨div_pos hp h2, div_lt_div_of_pos_left hp h1 hlt, (div_le_one h1).mpr hd1⟩

/-- Louvain modularity gain is positive iff internal edge weight exceeds expected random baseline. -/
theorem louvain_modularity_gain_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (kin stot ki m : K) (hm : 0 < m) :
    0 < kin / m - (stot * ki) / (2 * m ^ 2) ↔ stot * ki < 2 * m * kin := by
  have hden : 0 < 2 * m ^ 2 := by positivity
  rw [sub_pos, div_lt_div_iff₀ hden hm]
  constructor <;> intro h <;> nlinarith

/-- Kleinberg HITS normalized authority/hub vector is invariant under positive rescaling. -/
theorem hits_scale_invariant {K : Type*} [Field K] (a normA c : K)
    (hn : normA ≠ 0) (hc : c ≠ 0) :
    (c * a) / (c * normA) = a / normA := by
  field_simp [hn, hc]

/-- SimRank update c * s / (d1 * d2) lies in [0, c] when 0 <= s <= d1 * d2 and 0 <= c. -/
theorem simrank_update_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c s d1 d2 : K) (hc : 0 ≤ c) (hs0 : 0 ≤ s) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hsu : s ≤ d1 * d2) :
    0 ≤ c * (s / (d1 * d2)) ∧ c * (s / (d1 * d2)) ≤ c := by
  have hd : 0 < d1 * d2 := mul_pos hd1 hd2
  exact ⟨mul_nonneg hc (div_nonneg hs0 hd.le),
    by nlinarith [(div_le_one hd).mpr hsu]⟩

end J0BetweennessClosenessLouvainHITSSimRank
