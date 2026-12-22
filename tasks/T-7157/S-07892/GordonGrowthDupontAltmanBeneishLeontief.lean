import Mathlib.Tactic

/-!
# Gordon Growth, DuPont ROE, Altman Z-Score, Beneish M-Score, and Leontief Balance

Five corporate-finance, accounting, and input-output-economics theorems:
1. Gordon growth DDM monotonicity.
2. DuPont three-factor ROE identity.
3. Altman Z-score convex linearity.
4. Beneish M-score monotonicity.
5. Leontief balance iff.
-/

namespace GordonGrowthDupontAltmanBeneishLeontief

theorem gordon_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (D1 r g1 g2 : K) (hD : 0 < D1) (hg2 : g2 < r) (hlt : g1 < g2) :
    D1 / (r - g1) < D1 / (r - g2) :=
  div_lt_div_of_pos_left hD (by linarith) (by linarith)

theorem dupont_id {K : Type*} [Field K] (ni rev assets eq : K)
    (hr : rev ≠ 0) (ha : assets ≠ 0) :
    (ni / rev) * (rev / assets) * (assets / eq) = ni / eq := by
  field_simp [hr, ha]

theorem altman_lin {K : Type*} [CommRing K] (w1 w2 x1 x2 y1 y2 t : K) :
    w1 * (t * x1 + (1 - t) * y1) + w2 * (t * x2 + (1 - t) * y2) =
      t * (w1 * x1 + w2 * x2) + (1 - t) * (w1 * y1 + w2 * y2) := by
  ring

theorem beneish_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (base w x1 x2 : K) (hw : 0 < w) (hlt : x1 < x2) :
    base + w * x1 < base + w * x2 := by
  nlinarith

theorem leontief_iff {K : Type*} [CommRing K] (x Ax d : K) :
    x - Ax = d ↔ x = d + Ax :=
  ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩

end GordonGrowthDupontAltmanBeneishLeontief
