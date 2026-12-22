import Mathlib.Tactic

/-!
# Rayleigh-Benard, Boussinesq, Bond Number, Ohnesorge Number, and Fourier Number

Five buoyancy-driven-flow and dimensionless-group theorems:
1. Rayleigh-Benard critical ratio Ra / Ra_c > 1 iff Ra > Ra_c (convection onset).
2. Boussinesq buoyancy density shift rho0 * (1 - beta * dT) drops strictly as dT rises.
3. Bond number drho * g * L^2 / sig grows strictly with characteristic length L >= 0.
4. Ohnesorge squared number mu^2 / (rho * sig * L) decreases strictly with length scale L > 0.
5. Fourier diffusion number alpha * t / L^2 grows strictly with elapsed time t.
-/

namespace J0RayleighBenardBoussinesqBondOhnesorgeFourierNum

/-- Rayleigh-Benard convection onset: Ra / Rac > 1 iff Rac < Ra (for Rac > 0). -/
theorem rayleigh_benard_onset {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Ra Rac : K) (hRac : 0 < Rac) :
    1 < Ra / Rac ↔ Rac < Ra :=
  one_lt_div hRac

/-- Boussinesq density approximation rho0 * (1 - beta * dT) decreases strictly as dT increases. -/
theorem boussinesq_density_anti {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (rho0 beta dT1 dT2 : K) (hr : 0 < rho0) (hb : 0 < beta) (hlt : dT1 < dT2) :
    rho0 * (1 - beta * dT2) < rho0 * (1 - beta * dT1) := by
  have := mul_lt_mul_of_pos_left hlt hb
  nlinarith

/-- Bond number drho * g * L^2 / sig grows strictly with length L >= 0. -/
theorem bond_number_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (drho g L1 L2 sig : K) (hdr : 0 < drho) (hg : 0 < g) (hL1 : 0 ≤ L1)
    (hlt : L1 < L2) (hsig : 0 < sig) :
    drho * g * L1 ^ 2 / sig < drho * g * L2 ^ 2 / sig := by
  have hsq : L1 ^ 2 < L2 ^ 2 := by nlinarith
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsq (mul_pos hdr hg)) hsig

/-- Ohnesorge squared number mu^2 / (rho * sig * L) decreases strictly as length L grows. -/
theorem ohnesorge_sq_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu rho sig L1 L2 : K) (hmu : 0 < mu) (hr : 0 < rho) (hs : 0 < sig)
    (hL1 : 0 < L1) (hlt : L1 < L2) :
    mu ^ 2 / (rho * sig * L2) < mu ^ 2 / (rho * sig * L1) :=
  div_lt_div_of_pos_left (pow_pos hmu 2) (mul_pos (mul_pos hr hs) hL1)
    (mul_lt_mul_of_pos_left hlt (mul_pos hr hs))

/-- Fourier diffusion number alpha * t / L^2 grows strictly with time t. -/
theorem fourier_number_time_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (alpha t1 t2 L : K) (ha : 0 < alpha) (ht : t1 < t2) (hL : 0 < L) :
    alpha * t1 / L ^ 2 < alpha * t2 / L ^ 2 :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ht ha) (pow_pos hL 2)

end J0RayleighBenardBoussinesqBondOhnesorgeFourierNum
