import Mathlib.Tactic

/-!
# Piotroski F-Score, Boone Indicator, CES Production, Ramsey-Cass, and Ramsey Tax

Five fundamental-equity, competition-economics, and optimal-taxation theorems:
1. Piotroski indicator sum bounds.
2. Boone indicator marginal-cost antitonicity.
3. CES factor blend convex bounds.
4. Ramsey-Cass growth positivity iff.
5. Ramsey optimal tax elasticity antitonicity.
-/

namespace PiotroskiBooneCesRamseyCassRamseyTax

theorem piotroski_bounds {ι K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (f : ι → K) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    0 ≤ ∑ i ∈ s, f i ∧ ∑ i ∈ s, f i ≤ (s.card : K) :=
  ⟨Finset.sum_nonneg h0, (Finset.sum_le_sum h1).trans_eq (by simp)⟩

theorem boone_anti {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c1 c2 : K) (hb : 0 < b) (hlt : c1 < c2) : a - b * c2 < a - b * c1 := by
  nlinarith

theorem ces_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a x y : K) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hyx : y ≤ x) :
    y ≤ a * x + (1 - a) * y ∧ a * x + (1 - a) * y ≤ x :=
  ⟨by nlinarith, by nlinarith⟩

theorem rc_growth_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r rho sig : K) (hsig : 0 < sig) : 0 < (r - rho) / sig ↔ rho < r :=
  ⟨fun h => by nlinarith [div_mul_cancel₀ (r - rho) hsig.ne'],
   fun h => div_pos (by linarith) hsig⟩

theorem ramsey_tax_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (lam e1 e2 : K) (hl : 0 < lam) (he1 : 0 < e1) (hlt : e1 < e2) :
    lam / (e2 * (1 + lam)) < lam / (e1 * (1 + lam)) :=
  div_lt_div_of_pos_left hl (mul_pos he1 (by linarith)) (mul_lt_mul_of_pos_right hlt (by linarith))

end PiotroskiBooneCesRamseyCassRamseyTax
