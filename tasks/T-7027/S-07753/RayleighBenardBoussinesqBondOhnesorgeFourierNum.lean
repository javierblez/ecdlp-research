import Mathlib.Tactic

/-!
# Rayleigh-Benard, Boussinesq, Bond Number, Ohnesorge Number, and Fourier Number

Five buoyancy-driven-flow and dimensionless-group theorems:
1. Rayleigh-Benard convection onset iff.
2. Boussinesq buoyancy density antitonicity.
3. Bond number length monotonicity.
4. Ohnesorge squared number length antitonicity.
5. Fourier diffusion number time monotonicity.
-/

namespace RayleighBenardBoussinesqBondOhnesorgeFourierNum

theorem rb_onset {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Ra Rac : K) (hRac : 0 < Rac) : 1 < Ra / Rac ↔ Rac < Ra :=
  one_lt_div hRac

theorem boussinesq_anti {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (rho0 beta dT1 dT2 : K) (hr : 0 < rho0) (hb : 0 < beta) (hlt : dT1 < dT2) :
    rho0 * (1 - beta * dT2) < rho0 * (1 - beta * dT1) := by
  have := mul_lt_mul_of_pos_left hlt hb
  nlinarith

theorem bond_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (drho g L1 L2 sig : K) (hdr : 0 < drho) (hg : 0 < g) (hL1 : 0 ≤ L1)
    (hlt : L1 < L2) (hsig : 0 < sig) :
    drho * g * L1 ^ 2 / sig < drho * g * L2 ^ 2 / sig :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by nlinarith) (mul_pos hdr hg)) hsig

theorem ohnesorge_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu rho sig L1 L2 : K) (hmu : 0 < mu) (hr : 0 < rho) (hs : 0 < sig)
    (hL1 : 0 < L1) (hlt : L1 < L2) :
    mu ^ 2 / (rho * sig * L2) < mu ^ 2 / (rho * sig * L1) :=
  div_lt_div_of_pos_left (pow_pos hmu 2) (mul_pos (mul_pos hr hs) hL1)
    (mul_lt_mul_of_pos_left hlt (mul_pos hr hs))

theorem fourier_num_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (alpha t1 t2 L : K) (ha : 0 < alpha) (ht : t1 < t2) (hL : 0 < L) :
    alpha * t1 / L ^ 2 < alpha * t2 / L ^ 2 :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ht ha) (pow_pos hL 2)

end RayleighBenardBoussinesqBondOhnesorgeFourierNum
