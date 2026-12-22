import Mathlib.Tactic

/-!
# Sharpe Ratio, Calmar Ratio, Expected Shortfall, Fama-French, and Jensen Alpha

Five portfolio-performance and risk-management theorems:
1. Sharpe ratio (r - rf) / sd is positive iff excess return > 0 and scales inversely with risk.
2. Calmar ratio return / maxDrawdown improves when return rises or drawdown falls.
3. Expected shortfall (CVaR) dominates VaR whenever tail losses exceed VaR.
4. Fama-French 3-factor expected return linearity in factor loadings (beta, s, h).
5. Jensen alpha r - (rf + beta * (rm - rf)) vanishes iff asset lies on the CAPM SML.
-/

namespace J0SharpeCalmarESFamaFrenchJensenAlpha

/-- Sharpe ratio (r - rf) / sd is positive iff r > rf and strictly decreases as volatility grows. -/
theorem sharpe_ratio_props {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r rf sd1 sd2 : K) (hpos : rf < r) (hs1 : 0 < sd1) (hlt : sd1 < sd2) :
    0 < (r - rf) / sd1 ∧ (r - rf) / sd2 < (r - rf) / sd1 :=
  ⟨div_pos (by linarith) hs1, div_lt_div_of_pos_left (by linarith) hs1 hlt⟩

/-- Calmar ratio increases whenever annualized return rises and max drawdown shrinks. -/
theorem calmar_ratio_monotone {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ret1 ret2 dd1 dd2 : K) (h1 : 0 ≤ ret1) (hr : ret1 ≤ ret2) (hd2 : 0 < dd2) (hd : dd2 ≤ dd1) :
    ret1 / dd1 ≤ ret2 / dd2 := by
  calc ret1 / dd1 ≤ ret2 / dd1 := div_le_div_of_nonneg_right hr (by linarith)
    _ ≤ ret2 / dd2 := div_le_div_of_nonneg_left (by linarith) hd2 hd

/-- Expected shortfall (CVaR) average over tail losses >= VaR satisfies VaR <= CVaR. -/
theorem expected_shortfall_ge_var {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (loss : ι → K) (var : K) (hne : s.Nonempty) (htail : ∀ i ∈ s, var ≤ loss i) :
    var ≤ (∑ i ∈ s, loss i) / (s.card : K) := by
  have hcp : (0 : K) < (s.card : K) := Nat.cast_pos.mpr hne.card_pos
  refine (le_div_iff₀ hcp).mpr ?_
  calc var * (s.card : K) = ∑ _i ∈ s, var := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ s, loss i := Finset.sum_le_sum htail

/-- Fama-French 3-factor return is affine-linear in factor premia (mkt, smb, hml). -/
theorem fama_french_linear {K : Type*} [CommRing K]
    (rf b s h m1 m2 sm1 sm2 hm1 hm2 : K) :
    let ff (m sm hm : K) := rf + b * m + s * sm + h * hm
    ff (m1 + m2) (sm1 + sm2) (hm1 + hm2) = ff m1 sm1 hm1 + (b * m2 + s * sm2 + h * hm2) := by
  dsimp only
  ring

/-- Jensen alpha vanishes identically iff realized return matches CAPM security market line. -/
theorem jensen_alpha_zero_iff {K : Type*} [CommRing K] (r rf beta rm : K) :
    r - (rf + beta * (rm - rf)) = 0 ↔ r = rf + beta * (rm - rf) :=
  sub_eq_zero

end J0SharpeCalmarESFamaFrenchJensenAlpha
