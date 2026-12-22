import Mathlib.Tactic

/-!
# Kepler Third Law, Rayleigh-Jeans, Chandrasekhar, Jeans Mass, and Eddington

Five astrophysics theorems:
1. Kepler third law (T1/T2)^2 = (a1/a2)^3 ratio identity.
2. Rayleigh-Jeans radiance scaling in T and lambda.
3. Chandrasekhar limit quadratic scaling in Y_e.
4. Jeans instability mass-squared scaling in T^3 / rho.
5. Eddington luminosity-to-mass ratio constancy.
-/

namespace KeplerThirdRayleighJeansChandrasekhar

/-- Kepler third law orbital period-radius ratio identity. -/
theorem kepler_period_ratio {K : Type*} [Field K]
    (k a1 a2 T1 T2 : K) (hk : k ≠ 0) (ha2 : a2 ≠ 0) (hT2 : T2 ≠ 0)
    (h1 : T1 ^ 2 = k * a1 ^ 3) (h2 : T2 ^ 2 = k * a2 ^ 3) :
    (T1 / T2) ^ 2 = (a1 / a2) ^ 3 := by
  rw [div_pow, div_pow, h1, h2]
  field_simp [hk, pow_ne_zero 3 ha2]

/-- Rayleigh-Jeans law doubles with T and grows 16x when wavelength halves. -/
theorem rayleigh_jeans_laws {K : Type*} [Field K] [CharZero K] (c T lam : K) (hl : lam ≠ 0) :
    c * (2 * T) / lam ^ 4 = 2 * (c * T / lam ^ 4) ∧
    c * T / (lam / 2) ^ 4 = 16 * (c * T / lam ^ 4) := by
  exact ⟨by ring, by field_simp [hl]; ring⟩

/-- Chandrasekhar mass scales quadratically with electron fraction Y_e. -/
theorem chandrasekhar_scaling {K : Type*} [Field K] [CharZero K] (M0 ye : K) :
    4 * (M0 * (ye / 2) ^ 2) = M0 * ye ^ 2 := by
  ring

/-- Jeans mass squared scales as T^3 / rho. -/
theorem jeans_mass_scaling {K : Type*} [Field K] [CharZero K] (c T rho : K) (hr : rho ≠ 0) :
    c * (2 * T) ^ 3 / rho = 8 * (c * T ^ 3 / rho) ∧
    c * T ^ 3 / (2 * rho) = (c * T ^ 3 / rho) / 2 := by
  exact ⟨by ring, by field_simp [hr]⟩

/-- Eddington luminosity-to-mass ratio is independent of stellar mass. -/
theorem eddington_ratio_const {K : Type*} [Field K] (c M1 M2 : K) (h1 : M1 ≠ 0) (h2 : M2 ≠ 0) :
    (c * M1) / M1 = (c * M2) / M2 := by
  field_simp [h1, h2]

end KeplerThirdRayleighJeansChandrasekhar
