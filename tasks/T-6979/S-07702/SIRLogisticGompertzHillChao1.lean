import Mathlib.Tactic

/-!
# SIR Epidemic Model, Logistic Growth, Gompertz, Hill Equation, and Chao1 Estimator

Five mathematical-biology, epidemiology, and ecology theorems:
1. SIR total population conservation.
2. Logistic per-capita growth positivity iff N < K.
3. Gompertz deceleration nonnegativity on [0, 1].
4. Hill cooperative dose-response bounds and half-max midpoint.
5. Chao1 species-richness lower bound.
-/

namespace SIRLogisticGompertzHillChao1

theorem sir_conserved {K : Type*} [CommRing K] (S I R inc rec : K) :
    (S - inc) + (I + inc - rec) + (R + rec) = S + I + R := by
  ring

theorem logistic_pos_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r N cap : K) (hr : 0 < r) (hcap : 0 < cap) :
    0 < r * (1 - N / cap) ↔ N < cap := by
  constructor
  · intro h; exact (div_lt_one hcap).mp (by nlinarith)
  · intro h; exact mul_pos hr (by linarith [(div_lt_one hcap).mpr h])

theorem gompertz_nonneg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a u : K) (ha : 0 ≤ a) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    0 ≤ a * u * (1 - u) :=
  mul_nonneg (mul_nonneg ha h0) (by linarith)

theorem hill_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x k : K) (n : ℕ) (hx : 0 ≤ x) (hk : 0 < k) :
    0 ≤ x ^ n / (k ^ n + x ^ n) ∧ x ^ n / (k ^ n + x ^ n) < 1 ∧
      (x = k → x ^ n / (k ^ n + x ^ n) = 1 / 2) := by
  have hkn : 0 < k ^ n := pow_pos hk n
  have hxn : 0 ≤ x ^ n := pow_nonneg hx n
  exact ⟨div_nonneg hxn (by linarith), (div_lt_one (by linarith)).mpr (by linarith),
    fun h => by subst h; field_simp [hkn.ne']; ring⟩

theorem chao1_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (sobs f1 f2 : K) (hf2 : 0 < f2) :
    sobs ≤ sobs + f1 ^ 2 / (2 * f2) := by
  linarith [div_nonneg (sq_nonneg f1) (by linarith : (0 : K) ≤ 2 * f2)]

end SIRLogisticGompertzHillChao1
