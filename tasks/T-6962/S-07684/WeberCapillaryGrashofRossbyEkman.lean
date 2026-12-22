import Mathlib.Tactic

/-!
# Weber, Capillary, Grashof, Rossby, and Ekman Dimensionless Numbers

Five fluid-dynamics, multiphase-flow, and geophysical-fluid theorems:
1. Weber number velocity quadrupling.
2. Re * Ca = We factorization identity.
3. Grashof buoyancy monotonicity.
4. Rossby Coriolis dominance equivalence.
5. Ekman length doubling factor 1/4.
-/

namespace WeberCapillaryGrashofRossbyEkman

theorem weber_quad {K : Type*} [Field K] [CharZero K]
    (rho v L sig : K) (hsig : sig ≠ 0) :
    (rho * (2 * v) ^ 2 * L) / sig = 4 * ((rho * v ^ 2 * L) / sig) := by
  field_simp [hsig]; ring

theorem re_ca_eq_we {K : Type*} [Field K]
    (rho v L mu sig : K) (hmu : mu ≠ 0) (hsig : sig ≠ 0) :
    ((rho * v * L) / mu) * ((mu * v) / sig) = (rho * v ^ 2 * L) / sig := by
  field_simp [hmu, hsig]

theorem grashof_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (gbL3 nu2 dt1 dt2 : K) (hnum : 0 < gbL3) (hnu : 0 < nu2) (hlt : dt1 < dt2) :
    (gbL3 * dt1) / nu2 < (gbL3 * dt2) / nu2 :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hnum) hnu

theorem rossby_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (U L f : K) (hL : 0 < L) (hf : 0 < f) : U / (L * f) < 1 ↔ U < L * f :=
  div_lt_one (mul_pos hL hf)

theorem ekman_double {K : Type*} [Field K] [CharZero K]
    (nu f L : K) (hf : f ≠ 0) (hL : L ≠ 0) :
    nu / (f * (2 * L) ^ 2) = (nu / (f * L ^ 2)) / 4 := by
  field_simp [hf, hL]; ring

end WeberCapillaryGrashofRossbyEkman
