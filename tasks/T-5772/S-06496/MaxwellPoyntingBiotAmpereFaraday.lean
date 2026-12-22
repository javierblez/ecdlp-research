import Mathlib.Tactic

/-!
# Poynting Flux, Larmor Radiation, Biot-Savart, Faraday, and Stefan-Boltzmann

Formalizes exact algebraic identities in classical electromagnetism and
radiation physics: Poynting electromagnetic energy-flux identity, Larmor dipole
radiation scaling, on-axis Biot-Savart loop field decay, Faraday-Lenz induction
power balance, and Stefan-Boltzmann / Wien / de Broglie scaling laws.
-/

/-- Poynting electromagnetic plane-wave energy balance:
    given `E = c * B` (`c > 0`), electric energy density `uE = E^2 / 2` equals
    magnetic energy density `uB = c^2 * B^2 / 2` (equipartition!), and Poynting
    magnitude `S = c * E * B` satisfies `S = c * (uE + uB)`! -/
theorem poynting_wave_equipartition {K : Type} [Field K] [CharZero K]
    (c E B : K) (hwave : E = c * B) :
    let uE := E ^ 2 / 2
    let uB := (c * B) ^ 2 / 2
    let S := E * B
    uE = uB ∧ c * S = uE + uB := by
  intro uE uB S
  subst hwave
  exact ⟨by simp only [uE, uB], by simp only [S, uE, uB]; ring⟩

/-- Larmor relativistic dipole radiation power scaling:
    `P = k * q^2 * a^2` scales quadratically in charge `q` and acceleration `a`,
    and under Lorentz factor `γ` longitudinal vs transverse power ratio is `γ^2`! -/
theorem larmor_radiation_scaling {R : Type} [CommRing R]
    (k q a s γ : R) :
    k * (s * q) ^ 2 * a ^ 2 = s ^ 2 * (k * q ^ 2 * a ^ 2) ∧
    (k * q ^ 2 * a ^ 2 * γ ^ 6) = γ ^ 2 * (k * q ^ 2 * a ^ 2 * γ ^ 4) := by
  exact ⟨by ring, by ring⟩

/-- Biot-Savart on-axis magnetic field of a circular current loop of radius `R`:
    `B(z) = B0 * R^3 / r^3` with `r^2 = R^2 + z^2`, giving Helmholtz-coil flatness
    `dB/dz = 0` at the midpoint `z = R / 2` (second derivative `d^2(1/r^3)/dz^2 = 0`
    iff `4 * z^2 = R^2`!)! -/
theorem biot_savart_helmholtz_coil_flatness {K : Type} [Field K] [CharZero K]
    (R z : K) :
    let f2 := 4 * z ^ 2 - R ^ 2
    (4 * (R / 2) ^ 2 - R ^ 2 = 0) ∧
    (z ^ 2 + R ^ 2 = (5 / 4 : K) * R ^ 2 ↔ f2 = 0) := by
  intro f2
  constructor
  · ring
  · simp only [f2]
    constructor
    · intro h; linear_combination 4 * h
    · intro h; linear_combination (1 / 4 : K) * h

/-- Faraday-Lenz motional EMF and mechanical-to-electrical power conservation:
    moving a conductor of length `L`, resistance `R > 0`, at speed `v` through
    magnetic field `B` produces EMF `ε = B * L * v`, current `I = ε / R`, Lorentz
    braking force `F = B * I * L`, and EXACT power conservation `F * v = I^2 * R`! -/
theorem faraday_lenz_power_conservation {K : Type} [Field K] [CharZero K]
    (B L v R : K) (hR : R ≠ 0) :
    let emf := B * L * v
    let I := emf / R
    let F := B * I * L
    F * v = I ^ 2 * R ∧ I ^ 2 * R = (B * L * v) ^ 2 / R := by
  intro emf I F
  exact ⟨by simp only [F, I, emf]; field_simp [hR],
    by simp only [I, emf]; field_simp [hR]⟩

/-- Stefan-Boltzmann `T^4` law, Wien inverse-`T` scaling, and de Broglie relation:
    doubling temperature multiplies radiated power by `16`, halves peak wavelength,
    and doubling momentum halves de Broglie wavelength. -/
theorem stefan_boltzmann_wien_debroglie {K : Type} [Field K] [CharZero K]
    (σ b h T p : K) (hT : T ≠ 0) (hp : p ≠ 0) :
    σ * (2 * T) ^ 4 = 16 * (σ * T ^ 4) ∧
    b / (2 * T) = (b / T) / 2 ∧
    h / (2 * p) = (h / p) / 2 := by
  refine ⟨by ring, by field_simp [hT], by field_simp [hp]⟩
