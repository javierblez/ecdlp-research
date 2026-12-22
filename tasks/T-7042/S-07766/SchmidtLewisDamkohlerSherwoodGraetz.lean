import Mathlib.Tactic

/-!
# Schmidt, Lewis, Damkohler, Sherwood, and Graetz Numbers

Five mass-transfer and chemical-reactor dimensionless-group theorems:
1. Schmidt number viscosity monotonicity.
2. Lewis number Sc / Pr ratio identity.
3. Damkohler threshold iff.
4. Sherwood number linearity.
5. Graetz number length antitonicity.
-/

namespace SchmidtLewisDamkohlerSherwoodGraetz

theorem schmidt_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (nu1 nu2 D : K) (hlt : nu1 < nu2) (hD : 0 < D) : nu1 / D < nu2 / D :=
  div_lt_div_of_pos_right hlt hD

theorem lewis_id {K : Type*} [Field K] (nu alpha D : K)
    (hnu : nu ≠ 0) (halpha : alpha ≠ 0) (hD : D ≠ 0) :
    (nu / D) / (nu / alpha) = alpha / D := by
  field_simp [hnu, halpha, hD]

theorem damkohler_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k tau : K) (htau : 0 < tau) : 1 < k * tau ↔ 1 / tau < k :=
  (div_lt_iff₀ htau).symm

theorem sherwood_lin {K : Type*} [Field K] (h1 h2 L D a : K) :
    (h1 + a * h2) * L / D = h1 * L / D + a * (h2 * L / D) := by
  ring

theorem graetz_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (d Re Pr L1 L2 : K) (hd : 0 < d) (hRe : 0 < Re) (hPr : 0 < Pr)
    (hL1 : 0 < L1) (hlt : L1 < L2) :
    d * Re * Pr / L2 < d * Re * Pr / L1 :=
  div_lt_div_of_pos_left (mul_pos (mul_pos hd hRe) hPr) hL1 hlt

end SchmidtLewisDamkohlerSherwoodGraetz
