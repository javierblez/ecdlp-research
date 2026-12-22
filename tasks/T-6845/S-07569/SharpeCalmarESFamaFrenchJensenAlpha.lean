import Mathlib.Tactic

/-!
# Sharpe Ratio, Calmar Ratio, Expected Shortfall, Fama-French, and Jensen Alpha

Five portfolio-performance and risk-management theorems:
1. Sharpe ratio positivity and volatility monotonicity.
2. Calmar ratio monotonicity.
3. Expected shortfall >= VaR.
4. Fama-French 3-factor linearity.
5. Jensen alpha zero iff CAPM SML.
-/

namespace SharpeCalmarESFamaFrenchJensenAlpha

theorem sharpe_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r rf sd1 sd2 : K) (hpos : rf < r) (hs1 : 0 < sd1) (hlt : sd1 < sd2) :
    0 < (r - rf) / sd1 ∧ (r - rf) / sd2 < (r - rf) / sd1 :=
  ⟨div_pos (by linarith) hs1, div_lt_div_of_pos_left (by linarith) hs1 hlt⟩

theorem calmar_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ret1 ret2 dd1 dd2 : K) (h1 : 0 ≤ ret1) (hr : ret1 ≤ ret2) (hd2 : 0 < dd2) (hd : dd2 ≤ dd1) :
    ret1 / dd1 ≤ ret2 / dd2 := by
  calc ret1 / dd1 ≤ ret2 / dd1 := div_le_div_of_nonneg_right hr (by linarith)
    _ ≤ ret2 / dd2 := div_le_div_of_nonneg_left (by linarith) hd2 hd

theorem cvar_ge_var {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (loss : ι → K) (var : K) (hne : s.Nonempty) (htail : ∀ i ∈ s, var ≤ loss i) :
    var ≤ (∑ i ∈ s, loss i) / (s.card : K) := by
  refine (le_div_iff₀ (Nat.cast_pos.mpr hne.card_pos)).mpr ?_
  calc var * (s.card : K) = ∑ _i ∈ s, var := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ s, loss i := Finset.sum_le_sum htail

theorem ff_three_linear {K : Type*} [CommRing K]
    (rf b s h m1 m2 sm1 sm2 hm1 hm2 : K) :
    rf + b * (m1 + m2) + s * (sm1 + sm2) + h * (hm1 + hm2) =
      (rf + b * m1 + s * sm1 + h * hm1) + (b * m2 + s * sm2 + h * hm2) := by
  ring

theorem jensen_zero_iff {K : Type*} [CommRing K] (r rf beta rm : K) :
    r - (rf + beta * (rm - rf)) = 0 ↔ r = rf + beta * (rm - rf) :=
  sub_eq_zero

end SharpeCalmarESFamaFrenchJensenAlpha
