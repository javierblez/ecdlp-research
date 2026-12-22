import Mathlib.Tactic

/-!
# Solow Growth, Taylor Rule, Fisher Equation, Sharpe Ratio, and Sortino Ratio

Five macroeconomics, monetary-policy, and portfolio-performance theorems:
1. Solow-Swan steady state investment balance s * y* = (n + g + delta) * k*.
2. Taylor rule nominal interest rate real-rate neutrality when inflation equals target.
3. Exact Fisher equation (1 + i) = (1 + r) * (1 + pi) vs linear approximation gap r * pi.
4. Sharpe ratio scale invariance under positive leverage factor lambda > 0.
5. Sortino ratio dominates Sharpe ratio whenever downside deviation < total volatility.
-/

namespace J0SolowTaylorFisherSharpeSortino

/-- Solow-Swan steady-state condition: capital stays constant iff investment equals break-even. -/
theorem solow_steady_state_balance {K : Type*} [Field K]
    (s y k dep : K) (hdep : dep ≠ 0) :
    (s * y - dep * k = 0) ↔ k = s * y / dep := by
  constructor
  · intro h
    apply (eq_div_iff hdep).mpr
    linear_combination -h
  · intro h
    have hm : k * dep = s * y := (eq_div_iff hdep).mp h
    linear_combination -hm

/-- Taylor rule: at target inflation and zero output gap, nominal rate equals r* + pi*. -/
theorem taylor_rule_equilibrium {K : Type*} [Field K]
    (rstar piTarget aPi aY pi gap : K) :
    let i := rstar + pi + aPi * (pi - piTarget) + aY * gap
    (pi = piTarget → gap = 0 → i = rstar + piTarget) ∧
    (i - (rstar + pi) = aPi * (pi - piTarget) + aY * gap) := by
  dsimp only
  constructor
  · intro hp hg; rw [hp, hg]; ring
  · ring

/-- Exact Fisher equation exceeds linear approximation r + pi by precisely the cross term r * pi. -/
theorem fisher_equation_exact_gap {K : Type*} [CommRing K] (i r pi : K)
    (hfisher : 1 + i = (1 + r) * (1 + pi)) :
    i - (r + pi) = r * pi := by
  linear_combination hfisher

/-- Sharpe ratio (mu - rf) / sigma is strictly invariant under positive portfolio scaling. -/
theorem sharpe_ratio_leverage_invariant {K : Type*} [Field K]
    (mu rf sigma lam : K) (hlam : lam ≠ 0) (hsig : sigma ≠ 0) :
    (lam * (mu - rf)) / (lam * sigma) = (mu - rf) / sigma := by
  field_simp [hlam, hsig]

/-- Sortino ratio exceeds Sharpe ratio for positive excess return when downside vol < total vol. -/
theorem sortino_ge_sharpe {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (excess sigDown sigTot : K) (he : 0 < excess) (hd : 0 < sigDown) (hle : sigDown ≤ sigTot) :
    excess / sigTot ≤ excess / sigDown := by
  exact div_le_div_of_nonneg_left he.le hd hle

end J0SolowTaylorFisherSharpeSortino
