import Mathlib.Tactic

/-!
# Betweenness, Closeness, Louvain Modularity, Kleinberg HITS, and SimRank

Five network-centrality and link-analysis theorems:
1. Normalized betweenness bounds.
2. Closeness centrality monotonicity and bounds.
3. Louvain modularity gain sign equivalence.
4. Kleinberg HITS scale invariance.
5. SimRank update bounds.
-/

namespace BetweennessClosenessLouvainHITSSimRank

theorem betweenness_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s n : K) (hs0 : 0 ≤ s) (hn : 2 < n) (hsu : s ≤ (n - 1) * (n - 2)) :
    0 ≤ s / ((n - 1) * (n - 2)) ∧ s / ((n - 1) * (n - 2)) ≤ 1 := by
  have hd : 0 < (n - 1) * (n - 2) := mul_pos (by linarith) (by linarith)
  exact ⟨div_nonneg hs0 hd.le, (div_le_one hd).mpr hsu⟩

theorem closeness_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n d1 d2 : K) (hn : 1 < n) (hd1 : n - 1 ≤ d1) (hlt : d1 < d2) :
    0 < (n - 1) / d2 ∧ (n - 1) / d2 < (n - 1) / d1 ∧ (n - 1) / d1 ≤ 1 := by
  have hp : 0 < n - 1 := by linarith
  have h1 : 0 < d1 := by linarith
  exact ⟨div_pos hp (by linarith), div_lt_div_of_pos_left hp h1 hlt, (div_le_one h1).mpr hd1⟩

theorem louvain_gain_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (kin stot ki m : K) (hm : 0 < m) :
    0 < kin / m - (stot * ki) / (2 * m ^ 2) ↔ stot * ki < 2 * m * kin := by
  have hden : 0 < 2 * m ^ 2 := by positivity
  rw [sub_pos, div_lt_div_iff₀ hden hm]
  constructor <;> intro h <;> nlinarith

theorem hits_rescale_inv {K : Type*} [Field K] (a normA c : K)
    (hn : normA ≠ 0) (hc : c ≠ 0) :
    (c * a) / (c * normA) = a / normA := by
  field_simp [hn, hc]

theorem simrank_range {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c s d1 d2 : K) (hc : 0 ≤ c) (hs0 : 0 ≤ s) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hsu : s ≤ d1 * d2) :
    0 ≤ c * (s / (d1 * d2)) ∧ c * (s / (d1 * d2)) ≤ c := by
  have hd : 0 < d1 * d2 := mul_pos hd1 hd2
  exact ⟨mul_nonneg hc (div_nonneg hs0 hd.le), by nlinarith [(div_le_one hd).mpr hsu]⟩

end BetweennessClosenessLouvainHITSSimRank
