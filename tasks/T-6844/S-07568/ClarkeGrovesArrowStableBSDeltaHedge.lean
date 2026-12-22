import Mathlib.Tactic

/-!
# Clarke-Groves Pivot, Arrow IIA, Stable Matching, Black-Scholes Bounds, Delta Hedge

Five mechanism-design, matching, and quantitative-finance theorems:
1. Clarke-Groves tax nonnegativity.
2. Arrow weak Pareto transitivity.
3. Stable matching blocking-pair exclusion.
4. Black-Scholes European call no-arbitrage bounds.
5. Delta-hedged portfolio first-order invariance.
-/

namespace ClarkeGrovesArrowStableBSDeltaHedge

theorem clarke_groves_nonneg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (maxOther rest : K) (hdom : rest ≤ maxOther) :
    0 ≤ maxOther - rest ∧ (maxOther - rest = 0 ↔ maxOther = rest) :=
  ⟨by linarith, ⟨fun h => by linarith, fun h => by linarith⟩⟩

theorem arrow_pareto_trans {α : Type*} (pref : α → α → Prop)
    (htrans : ∀ x y z, pref x y → pref y z → pref x z)
    (a b c : α) (hab : pref a b) (hbc : pref b c) : pref a c :=
  htrans a b c hab hbc

theorem stable_no_blocking {K : Type*} [LinearOrder K]
    (mMatch wMatch mAlt wAlt : K)
    (hstable : ¬ (mMatch < mAlt ∧ wMatch < wAlt)) (hm : mMatch < mAlt) :
    wAlt ≤ wMatch :=
  le_of_not_gt (fun hw => hstable ⟨hm, hw⟩)

theorem bs_call_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (S Kp d C : K) (hlo : max 0 (S - Kp * d) ≤ C) (hhi : C ≤ S) :
    0 ≤ C ∧ S - Kp * d ≤ C ∧ C ≤ S :=
  ⟨le_trans (le_max_left _ _) hlo, le_trans (le_max_right _ _) hlo, hhi⟩

theorem delta_hedge_inv {K : Type*} [CommRing K] (C S delta dS : K) :
    (C + delta * dS) - delta * (S + dS) = C - delta * S := by
  ring

end ClarkeGrovesArrowStableBSDeltaHedge
