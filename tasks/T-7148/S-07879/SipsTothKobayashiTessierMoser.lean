import Mathlib.Tactic

/-!
# Sips Isotherm, Toth Isotherm, Kobayashi, Tessier, and Moser Equation

Five adsorption-heterogeneity and microbial-kinetics theorems:
1. Sips isotherm bounds.
2. Toth denominator positivity.
3. Kobayashi factor nonnegativity and symmetry.
4. Tessier saturation monotonicity.
5. Moser growth upper bound.
-/

namespace SipsTothKobayashiTessierMoser

theorem sips_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (qm x : K) (hq : 0 < qm) (hx : 0 ≤ x) :
    0 ≤ qm * x / (1 + x) ∧ qm * x / (1 + x) < qm := by
  have hd : 0 < 1 + x := by linarith
  exact ⟨div_nonneg (mul_nonneg hq.le hx) hd.le, (div_lt_iff₀ hd).mpr (by nlinarith)⟩

theorem toth_pos {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (b c : K) (n : ℕ) (hb : 0 < b) (hc : 0 ≤ c) : 0 < b + c ^ n := by
  linarith [pow_nonneg hc n]

theorem kobayashi_symm {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (k f1 f2 : K) (hk : 0 ≤ k) (h1 : 0 ≤ f1) (h2 : 0 ≤ f2) :
    0 ≤ k * f1 * f2 ∧ k * f1 * f2 = k * f2 * f1 :=
  ⟨mul_nonneg (mul_nonneg hk h1) h2, by ring⟩

theorem tessier_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (qm Ks x1 x2 : K) (hq : 0 < qm) (hK : 0 < Ks) (h1 : 0 ≤ x1) (hlt : x1 < x2) :
    qm * x1 / (Ks + x1) < qm * x2 / (Ks + x2) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos hq hK]

theorem moser_lt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu S Ks : K) (n : ℕ) (hmu : 0 < mu) (hS : 0 ≤ S) (hK : 0 < Ks) :
    mu * S ^ n / (Ks + S ^ n) < mu := by
  have hSn : 0 ≤ S ^ n := pow_nonneg hS n
  exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith)

end SipsTothKobayashiTessierMoser
