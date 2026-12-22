import Mathlib.Tactic

/-!
# Taylor Rule, Fisher Equation, Gordon Growth, Sharpe, and Sortino Ratios

Five macroeconomics and portfolio-performance theorems:
1. Taylor rule neutrality at target inflation and zero output gap.
2. Exact Fisher equation gap i - (r + pi) = r * pi.
3. Gordon constant-growth total return identity D1/P + g = r.
4. Sharpe ratio scale invariance under positive leverage.
5. Sortino ratio dominates Sharpe ratio whenever downside vol <= total vol.
-/

namespace SolowTaylorFisherSharpeSortino

/-- Taylor rule nominal interest rate reduces to neutral rate r* + pi* at target. -/
theorem taylor_rule_neutral {K : Type*} [Field K] (rstar piT aPi aY pi gap : K) :
    let i := rstar + pi + aPi * (pi - piT) + aY * gap
    (pi = piT → gap = 0 → i = rstar + piT) ∧
    i - (rstar + pi) = aPi * (pi - piT) + aY * gap := by
  dsimp only
  exact ⟨fun hp hg => by rw [hp, hg]; ring, by ring⟩

/-- Exact Fisher equation (1+i) = (1+r)*(1+pi) differs from r+pi by cross term r*pi. -/
theorem fisher_exact_cross_term {K : Type*} [CommRing K] (i r pi : K)
    (h : 1 + i = (1 + r) * (1 + pi)) : i - (r + pi) = r * pi := by
  linear_combination h

/-- Gordon dividend-discount model P = D1 / (r - g) obeys D1/P + g = r. -/
theorem gordon_growth_return {K : Type*} [Field K] (D1 r g : K)
    (hD : D1 ≠ 0) (hsp : r - g ≠ 0) :
    D1 / (D1 / (r - g)) + g = r := by
  field_simp [hD, hsp]
  ring

/-- Sharpe ratio (mu - rf)/sigma is invariant under positive leverage factor lam. -/
theorem sharpe_scale_invariant {K : Type*} [Field K] (mu rf sig lam : K)
    (hl : lam ≠ 0) (hs : sig ≠ 0) :
    (lam * (mu - rf)) / (lam * sig) = (mu - rf) / sig := by
  field_simp [hl, hs]

/-- Sortino ratio >= Sharpe ratio for positive excess return and downside <= total vol. -/
theorem sortino_dominates_sharpe {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ex sDown sTot : K) (he : 0 < ex) (hd : 0 < sDown) (hle : sDown ≤ sTot) :
    ex / sTot ≤ ex / sDown :=
  div_le_div_of_nonneg_left he.le hd hle

end SolowTaylorFisherSharpeSortino
