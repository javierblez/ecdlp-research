import Mathlib.Tactic

/-!
# Gordon Growth, DuPont ROE, Altman Z-Score, Beneish M-Score, and Leontief Balance

Five corporate-finance, accounting, and input-output-economics theorems:
1. Gordon growth DDM value D1 / (r - g) strictly increases as growth rate g approaches r.
2. DuPont 3-factor ROE identity (NI / Rev) * (Rev / A) * (A / Eq) = NI / Eq.
3. Altman Z-score weighted combination is linear in ratio vectors.
4. Beneish M-score baseline sum shifts strictly when any positive-weight ratio increases.
5. Leontief output balance (I - A) * x = d gives x = d + A * x.
-/

namespace J0GordonGrowthDupontAltmanBeneishLeontief

/-- Gordon growth model D1 / (r - g) increases strictly with growth rate g < r. -/
theorem gordon_growth_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (D1 r g1 g2 : K) (hD : 0 < D1) (hg2 : g2 < r) (hlt : g1 < g2) :
    D1 / (r - g1) < D1 / (r - g2) :=
  div_lt_div_of_pos_left hD (by linarith) (by linarith)

/-- DuPont three-factor identity: margin * turnover * leverage = return on equity. -/
theorem dupont_roe_id {K : Type*} [Field K] (ni rev assets eq : K)
    (hr : rev ≠ 0) (ha : assets ≠ 0) :
    (ni / rev) * (rev / assets) * (assets / eq) = ni / eq := by
  field_simp [hr, ha]

/-- Altman Z-score linear form preserves convex combinations of financial ratios. -/
theorem altman_z_linear {K : Type*} [CommRing K] (w1 w2 x1 x2 y1 y2 t : K) :
    w1 * (t * x1 + (1 - t) * y1) + w2 * (t * x2 + (1 - t) * y2) =
      t * (w1 * x1 + w2 * x2) + (1 - t) * (w1 * y1 + w2 * y2) := by
  ring

/-- Beneish M-score strictly grows when any positive-weight earnings index increases. -/
theorem beneish_score_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (base w x1 x2 : K) (hw : 0 < w) (hlt : x1 < x2) :
    base + w * x1 < base + w * x2 := by
  nlinarith

/-- Leontief input-output balance: x - Ax = d iff x = d + Ax. -/
theorem leontief_balance_iff {K : Type*} [CommRing K] (x Ax d : K) :
    x - Ax = d ↔ x = d + Ax :=
  ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩

end J0GordonGrowthDupontAltmanBeneishLeontief
