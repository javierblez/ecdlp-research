import Mathlib.Tactic

/-!
# Sips Isotherm, Toth Isotherm, Kobayashi, Tessier, and Moser Equation

Five adsorption-heterogeneity and microbial-kinetics theorems:
1. Sips isotherm qm * x / (1 + x) lies in [0, qm) for qm > 0 and x >= 0.
2. Toth isotherm denominator (b + c^t) is strictly positive for b > 0 and c >= 0.
3. Kobayashi multiplicative growth rate k * f1 * f2 is nonnegative and symmetric in f1, f2.
4. Tessier saturation proxy qm * x / (K + x) grows strictly with x >= 0.
5. Moser specific growth mu * S^n / (Ks + S^n) lies strictly below mu for Ks > 0, S >= 0.
-/

namespace J0SipsTothKobayashiTessierMoser

/-- Sips unified adsorption isotherm qm * x / (1 + x) lies in [0, qm). -/
theorem sips_isotherm_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (qm x : K) (hq : 0 < qm) (hx : 0 ≤ x) :
    0 ≤ qm * x / (1 + x) ∧ qm * x / (1 + x) < qm := by
  have hd : 0 < 1 + x := by linarith
  exact ⟨div_nonneg (mul_nonneg hq.le hx) hd.le, (div_lt_iff₀ hd).mpr (by nlinarith)⟩

/-- Toth isotherm heterogeneity denominator b + c^n is strictly positive for b > 0, c >= 0. -/
theorem toth_denom_pos {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (b c : K) (n : ℕ) (hb : 0 < b) (hc : 0 ≤ c) :
    0 < b + c ^ n := by
  linarith [pow_nonneg hc n]

/-- Kobayashi kinetic factor k * f1 * f2 is nonnegative and commutes in f1, f2. -/
theorem kobayashi_props {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (k f1 f2 : K) (hk : 0 ≤ k) (h1 : 0 ≤ f1) (h2 : 0 ≤ f2) :
    0 ≤ k * f1 * f2 ∧ k * f1 * f2 = k * f2 * f1 :=
  ⟨mul_nonneg (mul_nonneg hk h1) h2, by ring⟩

/-- Tessier saturation ratio qm * x / (Ks + x) grows strictly with x >= 0. -/
theorem tessier_sat_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (qm Ks x1 x2 : K) (hq : 0 < qm) (hK : 0 < Ks) (h1 : 0 ≤ x1) (hlt : x1 < x2) :
    qm * x1 / (Ks + x1) < qm * x2 / (Ks + x2) := by
  have hd1 : 0 < Ks + x1 := by linarith
  have hd2 : 0 < Ks + x2 := by linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith [mul_pos hq hK]

/-- Moser kinetic growth mu * S^n / (Ks + S^n) < mu for mu, Ks > 0 and S >= 0. -/
theorem moser_growth_lt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu S Ks : K) (n : ℕ) (hmu : 0 < mu) (hS : 0 ≤ S) (hK : 0 < Ks) :
    mu * S ^ n / (Ks + S ^ n) < mu := by
  have hSn : 0 ≤ S ^ n := pow_nonneg hS n
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

end J0SipsTothKobayashiTessierMoser
