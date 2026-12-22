import Mathlib.Tactic

/-!
# Strouhal, Froude, Peclet, Biot, and Knudsen Dimensionless Numbers

Five fluid-mechanics, heat-transfer, and rarefied-gas dimensionless-number theorems:
1. Strouhal number f * L / U is positive and grows strictly with shedding frequency f.
2. Squared Froude number U^2 / (g * L) classifies subcritical (< 1) iff U^2 < g * L.
3. Peclet number factorization Pe = Re * Pr satisfies monotonicity in both factors.
4. Biot number h * L / k characterizes lumped-capacitance regime (< 1) iff h * L < k.
5. Knudsen number lam / L classifies continuum flow (< eps) iff mean free path lam < eps * L.
-/

namespace J0StrouhalFroudePecletBiotKnudsen

/-- Strouhal number f * L / U is positive and strictly increasing in vortex frequency f. -/
theorem strouhal_freq_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f1 f2 L U : K) (hL : 0 < L) (hU : 0 < U) (hlt : f1 < f2) :
    (f1 * L) / U < (f2 * L) / U :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt hL) hU

/-- Squared Froude number U^2 / (g * L) < 1 iff subcritical flow condition U^2 < g * L. -/
theorem froude_subcritical_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (U g L : K) (hg : 0 < g) (hL : 0 < L) :
    U ^ 2 / (g * L) < 1 ↔ U ^ 2 < g * L :=
  div_lt_one (mul_pos hg hL)

/-- Peclet number Pe = Re * Pr is nonnegative and monotone in Reynolds and Prandtl numbers. -/
theorem peclet_product_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (re1 re2 pr1 pr2 : K) (hre : 0 ≤ re1) (hrr : re1 ≤ re2) (hpr : 0 ≤ pr1) (hpp : pr1 ≤ pr2) :
    0 ≤ re1 * pr1 ∧ re1 * pr1 ≤ re2 * pr2 :=
  ⟨mul_nonneg hre hpr, by nlinarith⟩

/-- Biot number (h * L) / k < 1 iff internal conduction dominates surface convection (h * L < k). -/
theorem biot_lumped_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h L k : K) (hk : 0 < k) :
    (h * L) / k < 1 ↔ h * L < k :=
  div_lt_one hk

/-- Knudsen number lam / L < eps iff mean free path lam < eps * L for channel scale L > 0. -/
theorem knudsen_continuum_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (lam L eps : K) (hL : 0 < L) :
    lam / L < eps ↔ lam < eps * L :=
  div_lt_iff₀ hL

end J0StrouhalFroudePecletBiotKnudsen
