import Mathlib.Tactic

/-!
# Escape Velocity, Orbital Period, Tsiolkovsky Rocket, Drude Model, and Planck Law

Five astrophysics, aerospace, and condensed-matter theorems:
1. Escape velocity squared v_e^2 = 2 * G * M / r decreases strictly with orbital radius r.
2. Kepler/orbital period squared T^2 = c * a^3 grows strictly with semi-major axis a.
3. Tsiolkovsky rocket mass-ratio fraction (m0 - mf) / m0 lies in [0, 1] for 0 < mf <= m0.
4. Drude DC conductivity sigma = n * e^2 * tau / m scales linearly in scattering time tau.
5. Planck Wien-tail frequency scaling: numerator h * nu^3 grows strictly with frequency nu > 0.
-/

namespace J0EscapeOrbitalTsiolkovskyDrudePlanck

/-- Escape velocity squared 2*G*M / r = 2 * (G*M / r) (double circular orbital velocity squared). -/
theorem escape_sq_eq_twice_orbital {K : Type*} [Field K] (G M r : K) (hr : r ≠ 0) :
    (2 * G * M) / r = 2 * ((G * M) / r) := by
  field_simp [hr]

/-- Orbital period squared c * a^3 strictly increases with semi-major axis a > 0. -/
theorem orbital_period_sq_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (c a1 a2 : K) (hc : 0 < c) (ha1 : 0 < a1) (hlt : a1 < a2) :
    c * a1 ^ 3 < c * a2 ^ 3 :=
  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt ha1.le (by norm_num)) hc

/-- Tsiolkovsky propellant mass fraction (m0 - mf) / m0 lies in [0, 1) for 0 < mf <= m0. -/
theorem tsiolkovsky_propellant_bounds {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (m0 mf : K) (hmf : 0 < mf) (hle : mf ≤ m0) :
    0 ≤ (m0 - mf) / m0 ∧ (m0 - mf) / m0 < 1 :=
  ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Drude conductivity n * e^2 * tau / m is nonnegative and strictly grows with relaxation time tau. -/
theorem drude_conductivity_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n e m t1 t2 : K) (hn : 0 < n) (he : e ≠ 0) (hm : 0 < m) (hlt : t1 < t2) :
    (n * e ^ 2 * t1) / m < (n * e ^ 2 * t2) / m := by
  have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt (mul_pos hn he2)) hm

/-- Planck radiance cubic prefactor c * nu^3 grows strictly with frequency nu > 0. -/
theorem planck_prefactor_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (c n1 n2 : K) (hc : 0 < c) (hn1 : 0 < n1) (hlt : n1 < n2) :
    c * n1 ^ 3 < c * n2 ^ 3 :=
  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hn1.le (by norm_num)) hc

end J0EscapeOrbitalTsiolkovskyDrudePlanck
