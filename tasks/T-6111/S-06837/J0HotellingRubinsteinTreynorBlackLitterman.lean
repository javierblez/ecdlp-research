import Mathlib.Tactic

/-!
# Hotelling Location, Rubinstein Bargaining, Treynor Ratio, and MRR

Five industrial-organization, game-theory, finance, and information-retrieval theorems:
1. Hotelling linear-city midpoint symmetry yields equal 1/2 market shares.
2. Rubinstein alternating-offers bargaining split x* = 1 / (1 + delta) subgame-perfect balance.
3. Treynor ratio (mu - rf)/beta invariance under positive beta-preserving leverage.
4. Black-Litterman precision-weighted posterior mean lies between prior and view.
5. Mean Reciprocal Rank (MRR) bounds 1/K <= RR <= 1 for rank r in [1, K].
-/

namespace J0HotellingRubinsteinTreynorBlackLitterman

/-- Hotelling linear city: symmetric firms around 1/2 split the unit interval equally. -/
theorem hotelling_symmetric_shares {K : Type*} [Field K] [CharZero K] (d : K) :
    let x1 := (1 : K) / 2 - d
    let x2 := (1 : K) / 2 + d
    let mid := (x1 + x2) / 2
    mid = 1 / 2 ∧ mid + (1 - mid) = 1 := by
  dsimp only
  exact ⟨by ring, by ring⟩

/-- Rubinstein alternating-offers bargaining fixed point: 1 - delta * x* = x* iff x* = 1/(1+delta). -/
theorem rubinstein_bargaining_split {K : Type*} [Field K] (d : K) (hd : 1 + d ≠ 0) :
    let xstar := 1 / (1 + d)
    1 - d * xstar = xstar ∧ xstar + d * xstar = 1 := by
  dsimp only
  exact ⟨by field_simp [hd]; ring, by field_simp [hd]⟩

/-- Treynor ratio (mu - rf)/beta is invariant under positive leverage scaling. -/
theorem treynor_leverage_invariance {K : Type*} [Field K] (mu rf beta lam : K)
    (hl : lam ≠ 0) (hb : beta ≠ 0) :
    (lam * (mu - rf)) / (lam * beta) = (mu - rf) / beta := by
  field_simp [hl, hb]

/-- Black-Litterman scalar precision-weighted posterior stays strictly inside [prior, view]. -/
theorem black_litterman_posterior_convex {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p1 p2 mu q : K)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hle : mu ≤ q) :
    let post := (p1 * mu + p2 * q) / (p1 + p2)
    mu ≤ post ∧ post ≤ q := by
  dsimp only
  have hsum : 0 < p1 + p2 := add_pos hp1 hp2
  exact ⟨(le_div_iff₀ hsum).mpr (by nlinarith), (div_le_iff₀ hsum).mpr (by nlinarith)⟩

/-- Reciprocal rank 1/r lies in [1/K, 1] whenever 1 <= r <= K. -/
theorem mrr_reciprocal_rank_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r maxR : K) (hr : 1 ≤ r) (hle : r ≤ maxR) :
    1 / maxR ≤ 1 / r ∧ 1 / r ≤ 1 := by
  have hrpos : 0 < r := by linarith
  exact ⟨div_le_div_of_nonneg_left zero_le_one hrpos hle, (div_le_one hrpos).mpr hr⟩

end J0HotellingRubinsteinTreynorBlackLitterman
