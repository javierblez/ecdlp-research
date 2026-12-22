import Mathlib.Tactic

/-!
# Solow-Swan, Harrod-Domar, Okun Law, Phillips Curve, and Taylor Rule

Five macroeconomics and monetary-policy theorems:
1. Solow-Swan net capital change s * y - d * k > 0 iff d * k < s * y.
2. Harrod-Domar warranted growth rate g = s / v satisfies v * g = s.
3. Okun law output loss -b * (u - u*) is strictly decreasing in unemployment u.
4. Phillips curve inflation pi_e - b * (u - u*) decreases strictly with unemployment gap.
5. Taylor rule nominal rate r* + pi + a * (pi - pi*) + b * y rises strictly with inflation pi.
-/

namespace J0SolowSwanHarrodDomarOkunPhillipsTaylorRule

/-- Solow-Swan capital accumulation s * y - d * k > 0 iff depreciation d * k < s * y. -/
theorem solow_swan_accum_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s y d k : K) :
    0 < s * y - d * k ↔ d * k < s * y :=
  ⟨fun h => by linarith, fun h => by linarith⟩

/-- Harrod-Domar growth relation: g = s / v gives capital-output identity v * g = s. -/
theorem harrod_domar_id {K : Type*} [Field K] (g s v : K) (hv : v ≠ 0) (h : g = s / v) :
    v * g = s := by
  rw [h, mul_div_cancel₀ _ hv]

/-- Okun law output gap -b * (u - un) strictly decreases as unemployment u rises (for b > 0). -/
theorem okun_law_anti {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (b u1 u2 un : K) (hb : 0 < b) (hlt : u1 < u2) :
    -b * (u2 - un) < -b * (u1 - un) := by
  nlinarith

/-- Phillips curve inflation piE - b * (u - un) drops strictly with unemployment u (for b > 0). -/
theorem phillips_curve_anti {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (piE b u1 u2 un : K) (hb : 0 < b) (hlt : u1 < u2) :
    piE - b * (u2 - un) < piE - b * (u1 - un) := by
  nlinarith

/-- Taylor principle: for a > 0, nominal target rises strictly faster than inflation pi. -/
theorem taylor_principle_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (rs pi1 pi2 pis a b y : K) (ha : 0 < a) (hlt : pi1 < pi2) :
    (rs + pi1 + a * (pi1 - pis) + b * y) - pi1 < (rs + pi2 + a * (pi2 - pis) + b * y) - pi2 := by
  nlinarith

end J0SolowSwanHarrodDomarOkunPhillipsTaylorRule
