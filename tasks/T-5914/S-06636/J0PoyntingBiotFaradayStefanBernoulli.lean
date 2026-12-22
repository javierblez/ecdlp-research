import Mathlib.Tactic

/-!
# Poynting Flux, Larmor Formula, Stefan-Boltzmann, Bernoulli, and Stokes Flow

Five classical electrodynamics, radiation, and fluid-mechanics theorems:
1. Electromagnetic Poynting energy conservation with plane-wave fields E = B.
2. Larmor dipole radiation power scaling with squared acceleration and charge.
3. Stefan-Boltzmann net radiative heat transfer factoring and positivity.
4. Incompressible Bernoulli head conservation and Venturi pressure drop.
5. Stokes drag force linearity in viscosity, radius, and terminal velocity balance.
-/

namespace J0PoyntingBiotFaradayStefanBernoulli

/-- Poynting flux S = E*B and energy density u = (E^2 + B^2)/2 obey u - S = (E - B)^2 / 2 >= 0. -/
theorem poynting_flux_energy_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E B : K) :
    E * B ≤ (E ^ 2 + B ^ 2) / 2 ∧ (E = B → E * B = (E ^ 2 + B ^ 2) / 2) := by
  constructor
  · nlinarith [sq_nonneg (E - B)]
  · intro h; rw [h]; ring

/-- Larmor radiation power scales quadratically with charge q and acceleration a. -/
theorem larmor_radiation_scaling {K : Type*} [Field K] [CharZero K]
    (k q a : K) :
    let P (qq aa : K) := k * qq ^ 2 * aa ^ 2
    P q (2 * a) = 4 * P q a ∧ P (2 * q) a = 4 * P q a ∧ P (-q) (-a) = P q a := by
  dsimp only
  refine ⟨by ring, by ring, by ring⟩

/-- Stefan-Boltzmann net flux T^4 - T0^4 factors cleanly and preserves temperature ordering. -/
theorem stefan_boltzmann_net_flux {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (sig T T0 : K) (hsig : 0 < sig) (hT0 : 0 ≤ T0) (hT : T0 < T) :
    sig * (T ^ 4 - T0 ^ 4) = sig * (T - T0) * (T + T0) * (T ^ 2 + T0 ^ 2) ∧
    0 < sig * (T ^ 4 - T0 ^ 4) := by
  refine ⟨by ring, ?_⟩
  have h1 : 0 < T - T0 := sub_pos.mpr hT
  have h2 : 0 < T + T0 := by linarith
  have h3 : 0 < T ^ 2 + T0 ^ 2 := by nlinarith
  have hfac : sig * (T ^ 4 - T0 ^ 4) = sig * (T - T0) * (T + T0) * (T ^ 2 + T0 ^ 2) := by ring
  rw [hfac]
  positivity

/-- Bernoulli equation implies Venturi pressure drop when flow accelerates in a constriction. -/
theorem bernoulli_venturi_pressure_drop {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (rho p1 p2 v1 v2 : K) (hrho : 0 < rho)
    (hbern : p1 + rho * v1 ^ 2 / 2 = p2 + rho * v2 ^ 2 / 2)
    (hv : 0 ≤ v1) (hacc : v1 < v2) :
    p1 - p2 = rho * (v2 ^ 2 - v1 ^ 2) / 2 ∧ p2 < p1 := by
  have hd : p1 - p2 = rho * (v2 ^ 2 - v1 ^ 2) / 2 := by linarith
  refine ⟨hd, ?_⟩
  have hvsq : v1 ^ 2 < v2 ^ 2 := by nlinarith
  have hpos : 0 < rho * (v2 ^ 2 - v1 ^ 2) / 2 := by positivity
  linarith

/-- Stokes terminal velocity balances gravitational buoyancy weight and drag 6*pi*mu*r*v. -/
theorem stokes_terminal_velocity {K : Type*} [Field K]
    (sixPi mu r v g drho : K)
    (hmu : mu ≠ 0) (hr : r ≠ 0) (hsp : sixPi ≠ 0)
    (hbal : sixPi * mu * r * v = drho * g * r ^ 3) :
    v = drho * g * r ^ 2 / (sixPi * mu) := by
  apply (eq_div_iff (mul_ne_zero hsp hmu)).mpr
  apply mul_right_cancel₀ hr
  linear_combination hbal

end J0PoyntingBiotFaradayStefanBernoulli
