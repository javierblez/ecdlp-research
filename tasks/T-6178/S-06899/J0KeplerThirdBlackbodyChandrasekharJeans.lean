import Mathlib.Tactic

/-!
# Kepler Third Law, Rayleigh-Jeans, Chandrasekhar, and Jeans Mass

Five astrophysics and cosmology theorems:
1. Kepler's third law T^2 = c * a^3 scaling ratio across two planetary orbits.
2. Rayleigh-Jeans spectral radiance proportionality to temperature T and inverse lambda^4.
3. Chandrasekhar mass limit scaling M_ch = k * (Y_e)^2 under composition change.
4. Jeans instability mass scaling M_J = c * T^(3/2) * rho^(-1/2) squared identity.
5. Eddington luminosity ratio L / M proportionality independent of mass.
-/

namespace J0KeplerThirdBlackbodyChandrasekharJeans

/-- Kepler's third law T^2 = k * a^3 implies (T1/T2)^2 = (a1/a2)^3. -/
theorem kepler_third_law_ratio {K : Type*} [Field K]
    (k a1 a2 T1 T2 : K) (hk : k ≠ 0) (ha2 : a2 ≠ 0) (hT2 : T2 ≠ 0)
    (h1 : T1 ^ 2 = k * a1 ^ 3) (h2 : T2 ^ 2 = k * a2 ^ 3) :
    (T1 / T2) ^ 2 = (a1 / a2) ^ 3 := by
  rw [div_pow, div_pow, h1, h2]
  field_simp [hk, pow_ne_zero 3 ha2]

/-- Rayleigh-Jeans law doubles radiance when T doubles and boosts 16x when wavelength halves. -/
theorem rayleigh_jeans_scaling {K : Type*} [Field K] [CharZero K]
    (c T lam : K) (hl : lam ≠ 0) :
    let B (temp w : K) := c * temp / w ^ 4
    B (2 * T) lam = 2 * B T lam ∧ B T (lam / 2) = 16 * B T lam := by
  dsimp only
  refine ⟨by ring, ?_⟩
  field_simp [hl]
  ring

/-- Chandrasekhar electron-fraction scaling over a CharZero field. -/
theorem chandrasekhar_ye_field {K : Type*} [Field K] [CharZero K] (M0 ye : K) :
    4 * (M0 * (ye / 2) ^ 2) = M0 * ye ^ 2 := by
  ring

/-- Jeans mass squared M_J^2 = c * T^3 / rho rises 8x when T doubles and drops 2x when rho doubles. -/
theorem jeans_mass_sq_scaling {K : Type*} [Field K] [CharZero K]
    (c T rho : K) (hr : rho ≠ 0) :
    let Msq (temp d : K) := c * temp ^ 3 / d
    Msq (2 * T) rho = 8 * Msq T rho ∧ Msq T (2 * rho) = Msq T rho / 2 := by
  dsimp only
  exact ⟨by ring, by field_simp [hr]⟩

/-- Eddington luminosity L_Edd = c * M gives constant light-to-mass ratio L_Edd / M = c. -/
theorem eddington_luminosity_ratio {K : Type*} [Field K] (c M1 M2 : K)
    (h1 : M1 ≠ 0) (h2 : M2 ≠ 0) :
    (c * M1) / M1 = (c * M2) / M2 := by
  field_simp [h1, h2]

end J0KeplerThirdBlackbodyChandrasekharJeans
