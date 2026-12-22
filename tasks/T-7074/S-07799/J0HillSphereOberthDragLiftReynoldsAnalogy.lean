import Mathlib.Tactic

/-!
# Hill Sphere, Oberth Effect, Drag Equation, Lift Equation, and Reynolds Analogy

Five astrodynamics, aerodynamics, and convective-heat-transfer theorems:
1. Hill sphere cubed radius r_H^3 = a^3 * m / (3 * M) scales linearly in secondary mass m.
2. Oberth effect: kinetic energy gain (v + dv)^2 - v^2 strictly increases with baseline speed v.
3. Aerodynamic drag (1/2) * rho * v^2 * Cd * A grows strictly with drag coefficient Cd.
4. Aerodynamic lift (1/2) * rho * v^2 * Cl * A vanishes iff Cl = 0 (for positive flow/area).
5. Reynolds analogy identity: St = Cf / 2 implies Cf = 2 * St.
-/

namespace J0HillSphereOberthDragLiftReynoldsAnalogy

/-- Hill sphere cubed radius a^3 * m / (3 * M) grows strictly with secondary mass m. -/
theorem hill_sphere_cube_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a m1 m2 M : K) (ha : 0 < a) (hm : m1 < m2) (hM : 0 < M) :
    a ^ 3 * m1 / (3 * M) < a ^ 3 * m2 / (3 * M) :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hm (pow_pos ha 3)) (by linarith)

/-- Oberth effect: delta(v^2) = (v + dv)^2 - v^2 strictly increases with baseline speed v. -/
theorem oberth_energy_gain_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (v1 v2 dv : K) (hlt : v1 < v2) (hdv : 0 < dv) :
    (v1 + dv) ^ 2 - v1 ^ 2 < (v2 + dv) ^ 2 - v2 ^ 2 := by
  nlinarith

/-- Aerodynamic drag force (1/2) * rho * v^2 * Cd * A grows strictly with Cd. -/
theorem drag_equation_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (rho v Cd1 Cd2 A : K) (hr : 0 < rho) (hv : v ≠ 0) (hC : Cd1 < Cd2) (hA : 0 < A) :
    rho * v ^ 2 * Cd1 * A / 2 < rho * v ^ 2 * Cd2 * A / 2 := by
  have hrv : 0 < rho * v ^ 2 := mul_pos hr (sq_pos_of_ne_zero hv)
  have h1 : rho * v ^ 2 * Cd1 < rho * v ^ 2 * Cd2 := mul_lt_mul_of_pos_left hC hrv
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h1 hA) (by norm_num)

/-- Aerodynamic lift rho * v^2 * Cl * A / 2 vanishes iff lift coeff Cl = 0. -/
theorem lift_equation_zero_iff {K : Type*} [Field K] [CharZero K]
    (rho v Cl A : K) (hr : rho ≠ 0) (hv : v ≠ 0) (hA : A ≠ 0) :
    rho * v ^ 2 * Cl * A / 2 = 0 ↔ Cl = 0 := by
  rw [div_eq_zero_iff, or_iff_left (by norm_num : (2 : K) ≠ 0), mul_eq_zero,
    or_iff_left hA, mul_eq_zero, or_iff_right (mul_ne_zero hr (pow_ne_zero 2 hv))]

/-- Reynolds analogy between Stanton number and skin friction: St = Cf / 2 iff Cf = 2 * St. -/
theorem reynolds_analogy_iff {K : Type*} [Field K] [CharZero K] (St Cf : K) :
    St = Cf / 2 ↔ Cf = 2 * St :=
  ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩

end J0HillSphereOberthDragLiftReynoldsAnalogy
