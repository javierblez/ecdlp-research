import Mathlib.Tactic

/-!
# Weber, Capillary, Grashof, Rossby, and Ekman Dimensionless Numbers

Five fluid-dynamics, multiphase-flow, and geophysical-fluid theorems:
1. Weber number rho * v^2 * L / sigma grows quadratically with flow speed v.
2. Capillary number mu * v / sigma satisfies We = Re * Ca factorization identity.
3. Grashof number g * beta * dT * L^3 / nu^2 grows strictly with temperature gap dT.
4. Rossby number U / (L * f) < 1 iff Coriolis rotation dominates inertia (U < L * f).
5. Ekman number nu / (f * L^2) shrinks strictly by factor 4 when length scale L doubles.
-/

namespace J0WeberCapillaryGrashofRossbyEkman

/-- Weber number (rho * v^2 * L) / sigma quadruples when velocity doubles. -/
theorem weber_velocity_quad {K : Type*} [Field K] [CharZero K]
    (rho v L sig : K) (hsig : sig ≠ 0) :
    (rho * (2 * v) ^ 2 * L) / sig = 4 * ((rho * v ^ 2 * L) / sig) := by
  field_simp [hsig]
  ring

/-- Fundamental capillary identity: Re * Ca = We identically for nonzero viscosity mu. -/
theorem reynolds_capillary_eq_weber {K : Type*} [Field K]
    (rho v L mu sig : K) (hmu : mu ≠ 0) (hsig : sig ≠ 0) :
    ((rho * v * L) / mu) * ((mu * v) / sig) = (rho * v ^ 2 * L) / sig := by
  field_simp [hmu, hsig]

/-- Grashof buoyancy ratio grows strictly with temperature difference dT > 0. -/
theorem grashof_dt_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (gbL3 nu2 dt1 dt2 : K) (hnum : 0 < gbL3) (hnu : 0 < nu2) (hlt : dt1 < dt2) :
    (gbL3 * dt1) / nu2 < (gbL3 * dt2) / nu2 :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hnum) hnu

/-- Rossby number U / (L * f) < 1 iff inertial speed U < L * f. -/
theorem rossby_coriolis_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (U L f : K) (hL : 0 < L) (hf : 0 < f) :
    U / (L * f) < 1 ↔ U < L * f :=
  div_lt_one (mul_pos hL hf)

/-- Ekman number nu / (f * L^2) drops by factor 4 when characteristic length L doubles. -/
theorem ekman_length_double {K : Type*} [Field K] [CharZero K]
    (nu f L : K) (hf : f ≠ 0) (hL : L ≠ 0) :
    nu / (f * (2 * L) ^ 2) = (nu / (f * L ^ 2)) / 4 := by
  field_simp [hf, hL]
  ring

end J0WeberCapillaryGrashofRossbyEkman
