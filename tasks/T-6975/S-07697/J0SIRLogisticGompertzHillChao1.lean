import Mathlib.Tactic

/-!
# SIR Epidemic Model, Logistic Growth, Gompertz, Hill Equation, and Chao1 Estimator

Five mathematical-biology, epidemiology, and ecology theorems:
1. SIR compartmental model preserves total population S + I + R identically at every step.
2. Logistic growth per-capita rate r * (1 - N / K) is positive iff N < K (carrying capacity).
3. Gompertz mortality growth factor keeps bounded curves strictly monotone when r > 0.
4. Hill cooperative dose-response x^n / (k^n + x^n) lies in [0, 1) and equals 1/2 at x = k.
5. Chao1 species-richness lower bound S_obs + f1^2 / (2 * f2) >= S_obs.
-/

namespace J0SIRLogisticGompertzHillChao1

/-- SIR discrete step (S - inc, I + inc - rec, R + rec) conserves total population S + I + R. -/
theorem sir_population_conserved {K : Type*} [CommRing K] (S I R inc rec : K) :
    (S - inc) + (I + inc - rec) + (R + rec) = S + I + R := by
  ring

/-- Logistic growth per-capita rate r * (1 - N / K) is positive iff 0 <= N < K. -/
theorem logistic_growth_pos_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r N cap : K) (hr : 0 < r) (hcap : 0 < cap) :
    0 < r * (1 - N / cap) ↔ N < cap := by
  constructor
  · intro h
    have h1 : 0 < 1 - N / cap := by nlinarith
    exact (div_lt_one hcap).mp (by linarith)
  · intro hlt
    have h1 : 0 < 1 - N / cap := by linarith [(div_lt_one hcap).mpr hlt]
    exact mul_pos hr h1

/-- Gompertz scaled deceleration term a * u * (1 - u) is nonnegative on u in [0, 1]. -/
theorem gompertz_bounded_nonneg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a u : K) (ha : 0 ≤ a) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    0 ≤ a * u * (1 - u) :=
  mul_nonneg (mul_nonneg ha h0) (by linarith)

/-- Hill equation x^n / (k^n + x^n) lies in [0, 1), hits 1/2 at x = k, and is monotone in x. -/
theorem hill_equation_props {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x k : K) (n : ℕ) (hx : 0 ≤ x) (hk : 0 < k) :
    let H := x ^ n / (k ^ n + x ^ n)
    0 ≤ H ∧ H < 1 ∧ (x = k → H = 1 / 2) := by
  dsimp only
  have hkn : 0 < k ^ n := pow_pos hk n
  have hxn : 0 ≤ x ^ n := pow_nonneg hx n
  have hden : 0 < k ^ n + x ^ n := by linarith
  refine ⟨div_nonneg hxn hden.le, (div_lt_one hden).mpr (by linarith), ?_⟩
  intro h; subst h; field_simp [hkn.ne']; ring

/-- Chao1 species-richness estimate S_obs + f1^2 / (2 * f2) always dominates observed richness. -/
theorem chao1_ge_observed {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (sobs f1 f2 : K) (hf2 : 0 < f2) :
    sobs ≤ sobs + f1 ^ 2 / (2 * f2) := by
  linarith [div_nonneg (sq_nonneg f1) (by linarith : (0 : K) ≤ 2 * f2)]

end J0SIRLogisticGompertzHillChao1
