import Mathlib.Tactic

/-!
# Piotroski F-Score, Boone Indicator, CES Production, Ramsey-Cass, and Ramsey Tax

Five fundamental-equity, competition-economics, and optimal-taxation theorems:
1. Piotroski sum of 9 binary indicators in [0, 1] lies in [0, 9].
2. Boone profit-elasticity slope -b * c strictly decreases with marginal cost c (for b > 0).
3. CES production aggregator (a * x + (1 - a) * y) stays in [min(x,y), max(x,y)] on [0, 1].
4. Ramsey-Cass-Koopmans consumption growth (r - rho) / sig > 0 iff rho < r.
5. Ramsey inverse-elasticity optimal tax t = lam / (e * (1 + lam)) > 0 for positive params.
-/

namespace J0PiotroskiBooneCesRamseyCassRamseyTax

/-- Piotroski F-score sum of indicator scores in [0, 1] lies in [0, |s|]. -/
theorem piotroski_score_bounds {ι K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (f : ι → K) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    0 ≤ ∑ i ∈ s, f i ∧ ∑ i ∈ s, f i ≤ (s.card : K) := by
  refine ⟨Finset.sum_nonneg h0, ?_⟩
  calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, (1 : K) := Finset.sum_le_sum h1
    _ = (s.card : K) := by simp

/-- Boone indicator profit curve a - b * c strictly decreases with marginal cost c. -/
theorem boone_indicator_anti {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c1 c2 : K) (hb : 0 < b) (hlt : c1 < c2) :
    a - b * c2 < a - b * c1 := by
  nlinarith

/-- CES weighted factor blend a * x + (1 - a) * y lies in [y, x] for a in [0, 1], y <= x. -/
theorem ces_blend_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a x y : K) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hyx : y ≤ x) :
    y ≤ a * x + (1 - a) * y ∧ a * x + (1 - a) * y ≤ x :=
  ⟨by nlinarith, by nlinarith⟩

/-- Ramsey-Cass-Koopmans Euler growth (r - rho) / sig > 0 iff rho < r (for sig > 0). -/
theorem ramsey_cass_growth_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r rho sig : K) (hsig : 0 < sig) :
    0 < (r - rho) / sig ↔ rho < r :=
  ⟨fun h => by nlinarith [div_mul_cancel₀ (r - rho) hsig.ne'],
   fun h => div_pos (by linarith) hsig⟩

/-- Ramsey inverse-elasticity optimal tax lam / (e * (1 + lam)) decreases with elasticity e. -/
theorem ramsey_tax_elasticity_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (lam e1 e2 : K) (hl : 0 < lam) (he1 : 0 < e1) (hlt : e1 < e2) :
    lam / (e2 * (1 + lam)) < lam / (e1 * (1 + lam)) :=
  div_lt_div_of_pos_left hl (mul_pos he1 (by linarith)) (mul_lt_mul_of_pos_right hlt (by linarith))

end J0PiotroskiBooneCesRamseyCassRamseyTax
