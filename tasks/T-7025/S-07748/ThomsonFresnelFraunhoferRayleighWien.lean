import Mathlib.Tactic

/-!
# Thomson Effect, Fresnel Reflectance, Fraunhofer, Rayleigh Criterion, and Wien Law

Five thermoelectricity and wave-optics theorems:
1. Thomson heat rate odd symmetry.
2. Fresnel normal reflectance bounds in [0, 1].
3. Fraunhofer factor nonnegativity and evenness.
4. Rayleigh aperture resolution monotonicity.
5. Wien displacement law inversion.
-/

namespace ThomsonFresnelFraunhoferRayleighWien

theorem thomson_symm {K : Type*} [CommRing K] (tau I dT : K) :
    tau * (-I) * dT = -(tau * I * dT) ∧ tau * (-I) * (-dT) = tau * I * dT :=
  ⟨by ring, by ring⟩

theorem fresnel_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n1 n2 : K) (h1 : 0 < n1) (h2 : 0 < n2) :
    0 ≤ ((n1 - n2) / (n1 + n2)) ^ 2 ∧ ((n1 - n2) / (n1 + n2)) ^ 2 ≤ 1 := by
  have hsum : 0 < n1 + n2 := by linarith
  refine ⟨sq_nonneg _, ?_⟩
  rw [div_pow, div_le_one (sq_pos_of_ne_zero hsum.ne')]
  nlinarith

theorem fraunhofer_props {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (I0 s : K) (hI : 0 ≤ I0) :
    0 ≤ I0 * s ^ 2 ∧ I0 * (-s) ^ 2 = I0 * s ^ 2 :=
  ⟨mul_nonneg hI (sq_nonneg s), by ring⟩

theorem rayleigh_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c lam D1 D2 : K) (hc : 0 < c) (hlam : 0 < lam) (hD1 : 0 < D1) (hlt : D1 < D2) :
    c * lam / D2 < c * lam / D1 :=
  div_lt_div_of_pos_left (mul_pos hc hlam) hD1 hlt

theorem wien_solve {K : Type*} [Field K] (lam T b : K) (hT : T ≠ 0) (h : lam * T = b) :
    lam = b / T :=
  (eq_div_iff hT).mpr h

end ThomsonFresnelFraunhoferRayleighWien
