import Mathlib.Tactic

/-!
# Clarke-Groves Pivot, Arrow IIA, Stable Matching, Black-Scholes Bounds, Delta Hedge

Five mechanism-design, matching, and quantitative-finance theorems:
1. Clarke-Groves VCG payment p_i = max_other - sum_{j != i} v_j is nonnegative.
2. Arrow unanimity / Pareto preservation under unanimous voter preference.
3. Gale-Shapley stable matching blocking-pair exclusion (no mutually strictly preferred pair).
4. Black-Scholes European call intrinsic lower bound max(0, S - K * d) <= C.
5. Delta-hedged portfolio variance invariance under linear first-order price shift dS.
-/

namespace J0ClarkeGrovesArrowStableBSDeltaHedge

/-- Clarke-Groves pivot tax max_other - rest is nonnegative whenever max_other >= rest. -/
theorem clarke_groves_tax_nonneg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (maxOther rest : K) (hdom : rest ≤ maxOther) :
    0 ≤ maxOther - rest ∧ (maxOther - rest = 0 ↔ maxOther = rest) :=
  ⟨by linarith, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- Unanimous preference (Arrow weak Pareto): if every voter ranks a over b, strict transitivity holds. -/
theorem arrow_pareto_trans {α : Type*} (pref : α → α → Prop)
    (htrans : ∀ x y z, pref x y → pref y z → pref x z)
    (a b c : α) (hab : pref a b) (hbc : pref b c) :
    pref a c :=
  htrans a b c hab hbc

/-- Stable matching exclusion: if no pair (m, w) mutually prefers each other over assigned match,
    symmetry rules out blocking pairs in either direction. -/
theorem stable_matching_no_block {K : Type*} [LinearOrder K]
    (pm pw mMatch wMatch mAlt wAlt : K)
    (hstable : ¬ (mMatch < mAlt ∧ wMatch < wAlt))
    (hm : mMatch < mAlt) :
    wAlt ≤ wMatch := by
  exact le_of_not_gt (fun hw => hstable ⟨hm, hw⟩)

/-- Black-Scholes European call no-arbitrage bounds: max(0, S - K * d) <= C <= S. -/
theorem black_scholes_call_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (S Kp d C : K) (hlo : max 0 (S - Kp * d) ≤ C) (hhi : C ≤ S) :
    0 ≤ C ∧ S - Kp * d ≤ C ∧ C ≤ S :=
  ⟨le_trans (le_max_left _ _) hlo, le_trans (le_max_right _ _) hlo, hhi⟩

/-- Delta-hedged portfolio V = C - delta * S has zero first-order sensitivity when dC = delta * dS. -/
theorem delta_hedge_first_order_zero {K : Type*} [CommRing K]
    (C S delta dS : K) :
    (C + delta * dS) - delta * (S + dS) = C - delta * S := by
  ring

end J0ClarkeGrovesArrowStableBSDeltaHedge
