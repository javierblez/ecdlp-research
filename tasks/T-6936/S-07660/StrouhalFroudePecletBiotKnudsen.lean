import Mathlib.Tactic

/-!
# Strouhal, Froude, Peclet, Biot, and Knudsen Dimensionless Numbers

Five fluid-mechanics, heat-transfer, and rarefied-gas theorems:
1. Strouhal frequency monotonicity.
2. Froude subcritical equivalence.
3. Peclet product monotonicity.
4. Biot lumped-capacitance equivalence.
5. Knudsen continuum flow equivalence.
-/

namespace StrouhalFroudePecletBiotKnudsen

theorem strouhal_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f1 f2 L U : K) (hL : 0 < L) (hU : 0 < U) (hlt : f1 < f2) :
    (f1 * L) / U < (f2 * L) / U :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt hL) hU

theorem froude_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (U g L : K) (hg : 0 < g) (hL : 0 < L) :
    U ^ 2 / (g * L) < 1 ↔ U ^ 2 < g * L :=
  div_lt_one (mul_pos hg hL)

theorem peclet_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (re1 re2 pr1 pr2 : K) (hre : 0 ≤ re1) (hrr : re1 ≤ re2) (hpr : 0 ≤ pr1) (hpp : pr1 ≤ pr2) :
    0 ≤ re1 * pr1 ∧ re1 * pr1 ≤ re2 * pr2 :=
  ⟨mul_nonneg hre hpr, by nlinarith⟩

theorem biot_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h L k : K) (hk : 0 < k) : (h * L) / k < 1 ↔ h * L < k :=
  div_lt_one hk

theorem knudsen_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (lam L eps : K) (hL : 0 < L) : lam / L < eps ↔ lam < eps * L :=
  div_lt_iff₀ hL

end StrouhalFroudePecletBiotKnudsen
