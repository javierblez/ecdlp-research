import Mathlib.Tactic

/-!
# Solow-Swan, Harrod-Domar, Okun Law, Phillips Curve, and Taylor Rule

Five macroeconomics and monetary-policy theorems:
1. Solow-Swan accumulation sign iff.
2. Harrod-Domar growth identity.
3. Okun law antitonicity.
4. Phillips curve antitonicity.
5. Taylor principle monotonicity.
-/

namespace SolowSwanHarrodDomarOkunPhillipsTaylorRule

theorem ss_accum_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s y d k : K) : 0 < s * y - d * k ↔ d * k < s * y :=
  ⟨fun h => by linarith, fun h => by linarith⟩

theorem hd_id {K : Type*} [Field K] (g s v : K) (hv : v ≠ 0) (h : g = s / v) : v * g = s := by
  rw [h, mul_div_cancel₀ _ hv]

theorem okun_anti {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (b u1 u2 un : K) (hb : 0 < b) (hlt : u1 < u2) : -b * (u2 - un) < -b * (u1 - un) := by
  nlinarith

theorem phillips_anti {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (piE b u1 u2 un : K) (hb : 0 < b) (hlt : u1 < u2) :
    piE - b * (u2 - un) < piE - b * (u1 - un) := by
  nlinarith

theorem taylor_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (rs pi1 pi2 pis a b y : K) (ha : 0 < a) (hlt : pi1 < pi2) :
    (rs + pi1 + a * (pi1 - pis) + b * y) - pi1 < (rs + pi2 + a * (pi2 - pis) + b * y) - pi2 := by
  nlinarith

end SolowSwanHarrodDomarOkunPhillipsTaylorRule
