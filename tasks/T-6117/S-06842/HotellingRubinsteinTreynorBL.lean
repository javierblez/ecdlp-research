import Mathlib.Tactic

/-!
# Hotelling Location, Rubinstein Bargaining, Treynor Ratio, Black-Litterman, and MRR

Five economics, portfolio-theory, and information-retrieval theorems:
1. Hotelling linear-city midpoint symmetry splits demand equally.
2. Rubinstein alternating-offers bargaining split fixed point x* = 1 / (1 + delta).
3. Treynor ratio leverage invariance under positive scaling.
4. Black-Litterman scalar precision-weighted posterior convexity.
5. Mean Reciprocal Rank (MRR) bounds 1/K <= 1/r <= 1.
-/

namespace HotellingRubinsteinTreynorBL

/-- Symmetric Hotelling firm locations around 1/2 yield equal market shares. -/
theorem hotelling_midpoint_symmetry {K : Type*} [Field K] [CharZero K] (d : K) :
    ((1 / 2 - d) + (1 / 2 + d)) / 2 = 1 / 2 := by
  ring

/-- Rubinstein alternating-offers subgame-perfect split satisfies 1 - d * x* = x*. -/
theorem rubinstein_fixed_point {K : Type*} [Field K] (d : K) (hd : 1 + d ≠ 0) :
    1 - d * (1 / (1 + d)) = 1 / (1 + d) ∧ (1 / (1 + d)) + d * (1 / (1 + d)) = 1 := by
  exact ⟨by field_simp [hd]; ring, by field_simp [hd]⟩

/-- Treynor ratio (mu - rf)/beta is invariant under positive leverage scaling. -/
theorem treynor_scale_invariant {K : Type*} [Field K] (mu rf beta lam : K)
    (hl : lam ≠ 0) (hb : beta ≠ 0) :
    (lam * (mu - rf)) / (lam * beta) = (mu - rf) / beta := by
  field_simp [hl, hb]

/-- Black-Litterman precision-weighted posterior mean lies between prior and view. -/
theorem black_litterman_convex {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p1 p2 mu q : K) (hp1 : 0 < p1) (hp2 : 0 < p2) (hle : mu ≤ q) :
    mu ≤ (p1 * mu + p2 * q) / (p1 + p2) ∧ (p1 * mu + p2 * q) / (p1 + p2) ≤ q := by
  have hs : 0 < p1 + p2 := add_pos hp1 hp2
  exact ⟨(le_div_iff₀ hs).mpr (by nlinarith), (div_le_iff₀ hs).mpr (by nlinarith)⟩

/-- Reciprocal rank 1/r lies in [1/K, 1] for 1 <= r <= K. -/
theorem mrr_rank_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r maxR : K) (hr : 1 ≤ r) (hle : r ≤ maxR) :
    1 / maxR ≤ 1 / r ∧ 1 / r ≤ 1 :=
  ⟨div_le_div_of_nonneg_left zero_le_one (by linarith) hle, (div_le_one (by linarith)).mpr hr⟩

end HotellingRubinsteinTreynorBL
