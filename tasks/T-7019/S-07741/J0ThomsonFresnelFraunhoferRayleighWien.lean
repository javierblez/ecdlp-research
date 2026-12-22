import Mathlib.Tactic

/-!
# Thomson Effect, Fresnel Reflectance, Fraunhofer, Rayleigh Criterion, and Wien Law

Five thermoelectricity and wave-optics theorems:
1. Thomson heat rate tau * I * dT reverses sign when either current I or gradient dT flips.
2. Fresnel normal-incidence reflectance ((n1 - n2) / (n1 + n2))^2 lies in [0, 1] for n1, n2 > 0.
3. Fraunhofer intensity factor I0 * s^2 is nonnegative and symmetric in s.
4. Rayleigh angular resolution 1.22 * lam / D strictly improves (decreases) as aperture D grows.
5. Wien displacement law lam * T = b implies lam = b / T for T != 0.
-/

namespace J0ThomsonFresnelFraunhoferRayleighWien

/-- Thomson thermoelectric power tau * I * dT is odd in both I and dT. -/
theorem thomson_odd {K : Type*} [CommRing K] (tau I dT : K) :
    tau * (-I) * dT = -(tau * I * dT) ∧ tau * (-I) * (-dT) = tau * I * dT :=
  ⟨by ring, by ring⟩

/-- Fresnel normal-incidence reflectance ((n1 - n2) / (n1 + n2))^2 lies in [0, 1] for n1, n2 > 0. -/
theorem fresnel_reflectance_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n1 n2 : K) (h1 : 0 < n1) (h2 : 0 < n2) :
    0 ≤ ((n1 - n2) / (n1 + n2)) ^ 2 ∧ ((n1 - n2) / (n1 + n2)) ^ 2 ≤ 1 := by
  have hsum : 0 < n1 + n2 := by linarith
  refine ⟨sq_nonneg _, ?_⟩
  rw [div_pow, div_le_one (sq_pos_of_ne_zero hsum.ne')]
  nlinarith

/-- Fraunhofer diffraction factor I0 * s^2 is nonnegative and even in s when I0 >= 0. -/
theorem fraunhofer_even_nonneg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (I0 s : K) (hI : 0 ≤ I0) :
    0 ≤ I0 * s ^ 2 ∧ I0 * (-s) ^ 2 = I0 * s ^ 2 :=
  ⟨mul_nonneg hI (sq_nonneg s), by ring⟩

/-- Rayleigh criterion angle c * lam / D decreases strictly as aperture diameter D increases. -/
theorem rayleigh_aperture_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c lam D1 D2 : K) (hc : 0 < c) (hlam : 0 < lam) (hD1 : 0 < D1) (hlt : D1 < D2) :
    c * lam / D2 < c * lam / D1 :=
  div_lt_div_of_pos_left (mul_pos hc hlam) hD1 hlt

/-- Wien displacement law: lam * T = b implies lam = b / T for T != 0. -/
theorem wien_displacement_solve {K : Type*} [Field K] (lam T b : K) (hT : T ≠ 0)
    (h : lam * T = b) :
    lam = b / T :=
  (eq_div_iff hT).mpr h

end J0ThomsonFresnelFraunhoferRayleighWien
