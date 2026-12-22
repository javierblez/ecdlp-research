import Mathlib.Tactic

/-!
# Dean Number, Taylor Number, Hartmann Number, Alfven Speed, and Magnetic Reynolds

Five curved-flow, rotating-flow, and magnetohydrodynamics theorems:
1. Dean squared number Re^2 * (D / (2 * R)) strictly decreases as bend radius R grows.
2. Taylor number 4 * omega^2 * R^4 / nu^2 is nonnegative and zero iff omega = 0.
3. Hartmann squared number B^2 * L^2 * sigma / mu grows strictly with magnetic field B >= 0.
4. Alfven speed squared B^2 / (mu0 * rho) is strictly positive iff B != 0.
5. Magnetic Reynolds number U * L / eta grows strictly with velocity U for L, eta > 0.
-/

namespace J0DeanTaylorHartmannAlfvenMagneticReynolds

/-- Dean squared number Re^2 * D / (2 * R) decreases strictly with bend radius R > 0. -/
theorem dean_sq_radius_anti {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Re D R1 R2 : K) (hRe : 0 < Re) (hD : 0 < D) (hR1 : 0 < R1) (hlt : R1 < R2) :
    Re ^ 2 * D / (2 * R2) < Re ^ 2 * D / (2 * R1) :=
  div_lt_div_of_pos_left (mul_pos (pow_pos hRe 2) hD) (by linarith) (by linarith)

/-- Taylor number 4 * omega^2 * R^4 / nu^2 >= 0 vanishes iff omega = 0 (for R, nu != 0). -/
theorem taylor_number_zero_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (om R nu : K) (hR : R ≠ 0) (hnu : nu ≠ 0) :
    0 ≤ 4 * om ^ 2 * R ^ 4 / nu ^ 2 ∧ (4 * om ^ 2 * R ^ 4 / nu ^ 2 = 0 ↔ om = 0) := by
  have hden : 0 < nu ^ 2 := sq_pos_of_ne_zero hnu
  refine ⟨div_nonneg (by positivity) hden.le, ?_⟩
  rw [div_eq_zero_iff, or_iff_left hden.ne', mul_eq_zero,
    or_iff_left (pow_ne_zero 4 hR), mul_eq_zero,
    or_iff_right (by norm_num : (4 : K) ≠ 0), sq_eq_zero_iff]

/-- Hartmann squared number B^2 * L^2 * sig / mu strictly increases with B >= 0. -/
theorem hartmann_sq_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (B1 B2 L sig mu : K) (hB1 : 0 ≤ B1) (hlt : B1 < B2)
    (hL : 0 < L) (hsig : 0 < sig) (hmu : 0 < mu) :
    B1 ^ 2 * L ^ 2 * sig / mu < B2 ^ 2 * L ^ 2 * sig / mu := by
  have hsq : B1 ^ 2 < B2 ^ 2 := by nlinarith
  have h1 : B1 ^ 2 * L ^ 2 < B2 ^ 2 * L ^ 2 := mul_lt_mul_of_pos_right hsq (pow_pos hL 2)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h1 hsig) hmu

/-- Alfven speed squared B^2 / (mu0 * rho) is strictly positive iff B != 0. -/
theorem alfven_sq_pos_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (B mu0 rho : K) (hmu : 0 < mu0) (hr : 0 < rho) :
    0 < B ^ 2 / (mu0 * rho) ↔ B ≠ 0 := by
  have hden : 0 < mu0 * rho := mul_pos hmu hr
  constructor
  · intro h hB; subst hB; simp at h
  · intro hB; exact div_pos (sq_pos_of_ne_zero hB) hden

/-- Magnetic Reynolds number U * L / eta grows strictly with flow speed U. -/
theorem magnetic_reynolds_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (U1 U2 L eta : K) (hlt : U1 < U2) (hL : 0 < L) (heta : 0 < eta) :
    U1 * L / eta < U2 * L / eta :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt hL) heta

end J0DeanTaylorHartmannAlfvenMagneticReynolds
