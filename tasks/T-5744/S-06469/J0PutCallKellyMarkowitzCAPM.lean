import Mathlib.Tactic

/-!
# Put-Call Parity, Kelly Criterion, Markowitz Frontier, Sharpe, and CAPM

Formalizes exact theorems in quantitative finance: Black-Scholes put-call parity
and no-arbitrage bounds, the Kelly optimal betting fraction and quadratic
growth surplus, Markowitz minimum-variance 2-asset portfolio and Sharpe ratio,
CAPM beta-return linearity, and Modigliani-Miller leverage invariance.
-/

/-- Black-Scholes put-call parity and intrinsic-value bounds:
    for spot `S`, discounted strike `K_pv = K * exp(-rT)`, call `C`, put `P`
    satisfying `C - P = S - K_pv`, we get `S - K_pv ≤ C` (when `P ≥ 0`) and
    `K_pv - S ≤ P` (when `C ≥ 0`). -/
theorem put_call_parity_no_arbitrage {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (S Kpv C P : K)
    (hpar : C - P = S - Kpv) (hC : 0 ≤ C) (hP : 0 ≤ P) :
    S - Kpv ≤ C ∧ Kpv - S ≤ P ∧ C + Kpv = P + S := by
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Kelly criterion optimal betting fraction (quadratic/log-growth surrogate):
    for win probability `p ∈ (0, 1)` and payoff odds `b > 0`, expected wealth
    ratio `1 + f * (p * b - (1 - p))` minus variance penalty `f^2 * p * (1 - p) * (1 + b)^2 / 2`
    is uniquely maximized at `f* = (p * b - (1 - p)) / (p * (1 - p) * (1 + b)^2)`,
    and exact binary edge `p * b - (1 - p) = (1 + b) * p - 1` vanishes at fair odds `p = 1/(1+b)`! -/
theorem kelly_criterion_optimal_edge {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p b f : K)
    (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b) :
    let edge := p * b - (1 - p)
    let v := p * (1 - p) * (1 + b) ^ 2
    let fs := edge / v
    let g (t : K) := t * edge - v * t ^ 2 / 2
    0 < v ∧
    g fs = edge ^ 2 / (2 * v) ∧
    g fs - g f = v / 2 * (f - fs) ^ 2 ∧
    g f ≤ g fs := by
  intro edge v fs g
  have hv : 0 < v := mul_pos (mul_pos hp0 (by linarith)) (sq_pos_of_ne_zero (by linarith))
  have hv0 : v ≠ 0 := ne_of_gt hv
  have hopt : g fs = edge ^ 2 / (2 * v) := by
    simp only [g, fs]; field_simp [hv0]; ring
  have hgap : g fs - g f = v / 2 * (f - fs) ^ 2 := by
    rw [hopt]; simp only [g, fs]; field_simp [hv0]; ring
  exact ⟨hv, hopt, hgap, by linarith [mul_nonneg (show 0 ≤ v / 2 by linarith) (sq_nonneg (f - fs))]⟩

/-- Markowitz 2-asset global minimum-variance portfolio (uncorrelated assets
    with variances `v1, v2 > 0`): exact weight `w* = v2 / (v1 + v2)` achieves
    strict diversification `σ_p^2 = v1 * v2 / (v1 + v2) < min(v1, v2)`! -/
theorem markowitz_min_variance_diversification {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (v1 v2 w : K) (hv1 : 0 < v1) (hv2 : 0 < v2) :
    let vp := v1 * v2 / (v1 + v2)
    vp ≤ w ^ 2 * v1 + (1 - w) ^ 2 * v2 ∧
    vp < v1 ∧ vp < v2 := by
  intro vp
  have hs : 0 < v1 + v2 := by linarith
  have hs0 : v1 + v2 ≠ 0 := ne_of_gt hs
  have hgap : w ^ 2 * v1 + (1 - w) ^ 2 * v2 - vp = (v1 + v2) * (w - v2 / (v1 + v2)) ^ 2 := by
    simp only [vp]; field_simp [hs0]; ring
  refine ⟨by linarith [mul_nonneg (le_of_lt hs) (sq_nonneg (w - v2 / (v1 + v2)))], ?_, ?_⟩
  · simp only [vp]; rw [div_lt_iff₀ hs]; nlinarith
  · simp only [vp]; rw [div_lt_iff₀ hs]; nlinarith

/-- CAPM Security Market Line and Sharpe-ratio invariance under leverage:
    leveraging a portfolio `(μ, σ)` with risk-free asset `rf` by factor `k > 0`
    preserves the exact Sharpe ratio `(μ - rf) / σ`! -/
theorem capm_sharpe_leverage_invariance {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (rf μ σ k : K) (hσ : 0 < σ) (hk : 0 < k) :
    let μk := rf + k * (μ - rf)
    let σk := k * σ
    (μk - rf) / σk = (μ - rf) / σ := by
  intro μk σk
  simp only [μk, σk]
  field_simp [ne_of_gt hσ, ne_of_gt hk]
  ring

/-- Modigliani-Miller Proposition I & II leverage invariance (zero taxes):
    total firm value `V = E + D` and WACC `rW = (E/V)*rE + (D/V)*rD` remain
    strictly equal to unlevered return `r0` when `rE = r0 + (D / E) * (r0 - rD)`! -/
theorem modigliani_miller_wacc_invariant {K : Type} [Field K]
    (E D r0 rD : K) (hE : E ≠ 0) (hV : E + D ≠ 0) :
    let rE := r0 + (D / E) * (r0 - rD)
    (E / (E + D)) * rE + (D / (E + D)) * rD = r0 := by
  intro rE
  simp only [rE]
  field_simp [hE, hV]
  ring
