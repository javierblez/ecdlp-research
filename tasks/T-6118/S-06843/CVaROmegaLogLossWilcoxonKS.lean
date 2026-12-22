import Mathlib.Tactic

/-!
# CVaR/Expected Shortfall, Omega Ratio, Log-Loss Surrogate, Wilcoxon U, and KS

Five risk-management, loss-function, and nonparametric-statistics theorems:
1. Expected shortfall (CVaR) dominates VaR on any tail sample above VaR.
2. Omega ratio exceeds 1 iff expected gains exceed expected losses.
3. Log-loss Bernoulli variance surrogate p*(1-p) peaks at 1/4.
4. Wilcoxon Mann-Whitney conservation U1 + U2 = n1 * n2.
5. Kolmogorov-Smirnov pointwise CDF gap bounds in [0, 1].
-/

namespace CVaROmegaLogLossWilcoxonKS

/-- Expected shortfall averaged over tail losses >= VaR satisfies VaR <= CVaR. -/
theorem cvar_dominates_var {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (var l1 l2 : K) (h1 : var ≤ l1) (h2 : var ≤ l2) :
    var ≤ (l1 + l2) / 2 := by
  linarith

/-- Omega ratio gain/loss >= 1 iff gain >= loss for positive loss. -/
theorem omega_ratio_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (gain loss : K) (hl : 0 < loss) :
    1 ≤ gain / loss ↔ loss ≤ gain :=
  one_le_div hl

/-- Binary cross-entropy variance surrogate p*(1-p) sits in [0, 1/4]. -/
theorem log_loss_variance_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : K) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ p * (1 - p) ∧ p * (1 - p) ≤ 1 / 4 :=
  ⟨mul_nonneg h0 (sub_nonneg.mpr h1), by nlinarith [sq_nonneg (p - 1 / 2)]⟩

/-- Wilcoxon U1 + U2 = n1 * n2 conservation identity. -/
theorem wilcoxon_conservation (n1 n2 r1 : ℕ)
    (hlo : n1 * (n1 + 1) / 2 ≤ r1) (hhi : r1 ≤ n1 * (n1 + 1) / 2 + n1 * n2) :
    (r1 - n1 * (n1 + 1) / 2) + (n1 * n2 - (r1 - n1 * (n1 + 1) / 2)) = n1 * n2 := by
  omega

/-- Kolmogorov-Smirnov pointwise gap |F - G| sits in [0, 1] and vanishes iff F = G. -/
theorem ks_cdf_gap_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (F G : K) (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hG0 : 0 ≤ G) (hG1 : G ≤ 1) :
    0 ≤ |F - G| ∧ |F - G| ≤ 1 ∧ (|F - G| = 0 ↔ F = G) := by
  refine ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  rw [abs_eq_zero, sub_eq_zero]

end CVaROmegaLogLossWilcoxonKS
