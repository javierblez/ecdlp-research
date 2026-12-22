import Mathlib.Tactic

/-!
# Schmidt, Lewis, Damkohler, Sherwood, and Graetz Numbers

Five mass-transfer and chemical-reactor dimensionless-group theorems:
1. Schmidt number nu / D strictly increases with momentum diffusivity nu.
2. Lewis number alpha / D = Sc / Pr identity when D, nu, alpha are nonzero.
3. Damkohler number k * tau > 1 iff k > 1 / tau for residence time tau > 0.
4. Sherwood number h * L / D scales linearly in mass-transfer coefficient h.
5. Graetz number (D_h / L) * Re * Pr strictly decreases as pipe length L increases.
-/

namespace J0SchmidtLewisDamkohlerSherwoodGraetz

/-- Schmidt number nu / D increases strictly with kinematic viscosity nu for D > 0. -/
theorem schmidt_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (nu1 nu2 D : K) (hlt : nu1 < nu2) (hD : 0 < D) :
    nu1 / D < nu2 / D :=
  div_lt_div_of_pos_right hlt hD

/-- Lewis number identity: Sc / Pr = (nu / D) / (nu / alpha) = alpha / D. -/
theorem lewis_sc_pr_id {K : Type*} [Field K] (nu alpha D : K)
    (hnu : nu ≠ 0) (halpha : alpha ≠ 0) (hD : D ≠ 0) :
    (nu / D) / (nu / alpha) = alpha / D := by
  field_simp [hnu, halpha, hD]

/-- Damkohler reaction-regime threshold: 1 < k * tau iff 1 / tau < k for tau > 0. -/
theorem damkohler_threshold {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k tau : K) (htau : 0 < tau) :
    1 < k * tau ↔ 1 / tau < k := by
  rw [div_lt_iff₀ htau]

/-- Sherwood number h * L / D is linear in convective coefficient h and zero at h = 0. -/
theorem sherwood_linear {K : Type*} [Field K] (h1 h2 L D a : K) :
    (h1 + a * h2) * L / D = h1 * L / D + a * (h2 * L / D) := by
  ring

/-- Graetz number d * Re * Pr / L strictly decreases with duct length L > 0. -/
theorem graetz_length_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (d Re Pr L1 L2 : K) (hd : 0 < d) (hRe : 0 < Re) (hPr : 0 < Pr)
    (hL1 : 0 < L1) (hlt : L1 < L2) :
    d * Re * Pr / L2 < d * Re * Pr / L1 :=
  div_lt_div_of_pos_left (mul_pos (mul_pos hd hRe) hPr) hL1 hlt

end J0SchmidtLewisDamkohlerSherwoodGraetz
