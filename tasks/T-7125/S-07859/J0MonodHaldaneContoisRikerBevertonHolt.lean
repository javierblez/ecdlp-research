import Mathlib.Tactic

/-!
# Monod Growth, Haldane Inhibition, Contois, Ricker Model, and Beverton-Holt

Five bioprocess-kinetics and population-dynamics theorems:
1. Monod microbial growth rate mu_max * S / (Ks + S) lies in [0, mu_max) for S >= 0, Ks > 0.
2. Haldane substrate-inhibition denominator Ks + S + S^2 / Ki is strictly positive.
3. Contois specific growth mu_max * S / (B * X + S) lies in [0, mu_max) for S >= 0, B*X > 0.
4. Ricker population update N * g is nonnegative for nonnegative population N and factor g.
5. Beverton-Holt recruitment R0 * N / (1 + N / M) is strictly bounded above by R0 * M.
-/

namespace J0MonodHaldaneContoisRikerBevertonHolt

/-- Monod growth rate mu * S / (Ks + S) lies in [0, mu) for mu > 0, S >= 0, Ks > 0. -/
theorem monod_growth_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu S Ks : K) (hmu : 0 < mu) (hS : 0 ≤ S) (hK : 0 < Ks) :
    0 ≤ mu * S / (Ks + S) ∧ mu * S / (Ks + S) < mu := by
  have hd : 0 < Ks + S := by linarith
  refine ⟨div_nonneg (mul_nonneg hmu.le hS) hd.le, ?_⟩
  rw [div_lt_iff₀ hd]
  nlinarith

/-- Haldane substrate-inhibition denominator Ks + S + S^2 / Ki is strictly positive. -/
theorem haldane_denom_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Ks S Ki : K) (hK : 0 < Ks) (hS : 0 ≤ S) (hKi : 0 < Ki) :
    0 < Ks + S + S ^ 2 / Ki := by
  have h1 : 0 ≤ S ^ 2 / Ki := div_nonneg (sq_nonneg S) hKi.le
  linarith

/-- Contois growth rate mu * S / (B * X + S) is strictly below mu for B, X > 0 and S >= 0. -/
theorem contois_growth_lt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu S B X : K) (hmu : 0 < mu) (hS : 0 ≤ S) (hB : 0 < B) (hX : 0 < X) :
    mu * S / (B * X + S) < mu := by
  have hBX : 0 < B * X := mul_pos hB hX
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- Ricker model next-generation stock N * g is nonnegative and zero at extinction N = 0. -/
theorem ricker_nonneg_zero {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (N g : K) (hN : 0 ≤ N) (hg : 0 ≤ g) :
    0 ≤ N * g ∧ (0 : K) * g = 0 :=
  ⟨mul_nonneg hN hg, zero_mul g⟩

/-- Beverton-Holt recruitment R0 * N / (1 + N / M) < R0 * M for R0, M > 0 and N >= 0. -/
theorem beverton_holt_cap {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (R0 N M : K) (hR : 0 < R0) (hN : 0 ≤ N) (hM : 0 < M) :
    R0 * N / (1 + N / M) < R0 * M := by
  have hd : 0 < 1 + N / M := by linarith [div_nonneg hN hM.le]
  rw [div_lt_iff₀ hd]
  have hmul : (N / M) * M = N := div_mul_cancel₀ N hM.ne'
  nlinarith

end J0MonodHaldaneContoisRikerBevertonHolt
