import Mathlib
import Mathlib.Tactic

/-!
# `ECDLP.R1023.H3`: `G_6`-quotient parallel circuit width-depth and area-time conservation

On prime-order `j = 0` CM curves
`E_b / F_p : y^2 = x^3 + b` (`a = 0`, `b in F_p^*`, pseudo-Mersenne prime
`p = 2^k - c ≡ 1 (mod 3)`, prime order `r = #E_b(F_p) > 3`, cofactor `h = 1`),
the order-3 endomorphism `phi(x, y) = (beta x, y)` and negation generate
`G_6`, which acts freely on the `r - 1` non-identity points and gives
`N_6 = (r - 1) / 6` orbits.  A parallel `G_6`-quotient collision circuit of
width `P >= 1` and depth `D >= 1` performs work `W = P * D`; the calibrated
birthday floor for work reads

    6 * c * (P * D)^2 >= r - 1.

This file proves `ECDLP.R1023.H3_proof`: for every parallel classical
circuit of width `P >= 1`, depth `D >= 1`, and width cap `P <= P_max`
satisfying the work floor `6 * c * (P * D)^2 >= r - 1`, both

    6 * c * P_max^2 * D^2 >= r - 1      (bounded-width depth floor)

and

    6 * c * P * (P * D^2) >= r - 1     (area-time product floor)

hold.  The area-time expression `P * (P * D^2) = (P * D)^2` is the exact
parallel area-time product `AT = P * D^2` multiplied by the width `P`, so
the floor is invariant under accounting the same work either as width times
depth or as width times area-time.  In particular, widening a circuit from
`P` to `P_max` only increases the work capacity, so any depth feasible at
width `P` also satisfies the `P_max` depth floor; and the floor certifies
that no `G_6`-quotient parallel circuit reaches `o(sqrt(r))` depth or
`o(sqrt(r))` area-time work against the calibrated `sqrt(6)` order-6
Pollard-rho baseline.

Every theorem below is proved with zero `sorry` and zero custom axioms.
-/

open Nat

namespace ECDLP
namespace R1023

/-- Monotonicity of squaring on `Nat`. -/
theorem sq_mono {a b : Nat} (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  exact Nat.pow_le_pow_left h 2

/-- Multiplying a nonnegative natural floor by a positive factor preserves
the inequality. -/
theorem mul_floor {a b k : Nat} (h : a ≤ b) : k * a ≤ k * b :=
  Nat.mul_le_mul_left k h

/-- Exact identity: width times area-time equals squared work. -/
theorem width_mul_area_time (P D : Nat) :
    P * (P * D ^ 2) = (P * D) ^ 2 := by
  ring

/-- Exact identity: squared work equals squared width times squared depth. -/
theorem work_sq_eq (P D : Nat) :
    (P * D) ^ 2 = P ^ 2 * D ^ 2 := by
  ring

/-- Bounded-width depth floor: if a width-`P` circuit has depth `D` and the
`G_6`-quotient work floor holds, then any width cap `P_max >= P` satisfies
`6 * c * P_max^2 * D^2 >= r - 1`. -/
theorem bounded_width_depth_floor (r c P D Pmax : Nat)
    (hPle : P ≤ Pmax)
    (hwork : r - 1 ≤ 6 * c * (P * D) ^ 2) :
    r - 1 ≤ 6 * c * Pmax ^ 2 * D ^ 2 := by
  have hPD : P * D ≤ Pmax * D := Nat.mul_le_mul_right D hPle
  have hsq : (P * D) ^ 2 ≤ (Pmax * D) ^ 2 := sq_mono hPD
  have h1 : (P * D) ^ 2 = P ^ 2 * D ^ 2 := work_sq_eq P D
  have h2 : (Pmax * D) ^ 2 = Pmax ^ 2 * D ^ 2 := work_sq_eq Pmax D
  have h12 : 6 * c * (P * D) ^ 2 ≤ 6 * c * (Pmax ^ 2 * D ^ 2) := by
    have h := Nat.mul_le_mul_left (6 * c) hsq
    simpa [h1, h2] using h
  have h3 : 6 * c * (Pmax ^ 2 * D ^ 2) = 6 * c * Pmax ^ 2 * D ^ 2 := by
    ring
  exact le_trans hwork (by simpa [h3] using h12)

/-- Area-time product floor: the `G_6`-quotient work floor is equivalent to
`6 * c * P * (P * D^2) >= r - 1`. -/
theorem area_time_floor (r c P D : Nat)
    (hwork : r - 1 ≤ 6 * c * (P * D) ^ 2) :
    r - 1 ≤ 6 * c * P * (P * D ^ 2) := by
  have h : 6 * c * P * (P * D ^ 2) = 6 * c * (P * D) ^ 2 := by
    rw [mul_assoc]
    congr 1
    exact width_mul_area_time P D
  rw [h]
  exact hwork

/-- `ECDLP.R1023.H3_proof`: `G_6`-quotient parallel circuit width-depth and
area-time conservation.  For `r >= 1`, `c >= 1`, width `P >= 1`, depth
`D >= 1`, width cap `P <= P_max`, and work floor
`6 * c * (P * D)^2 >= r - 1`, both the bounded-width depth floor
`6 * c * P_max^2 * D^2 >= r - 1` and the area-time product floor
`6 * c * P * (P * D^2) >= r - 1` hold. -/
theorem H3_proof (r c P D Pmax : Nat)
    (hr : 1 ≤ r)
    (hc : 1 ≤ c)
    (hP : 1 ≤ P)
    (hD : 1 ≤ D)
    (hPle : P ≤ Pmax)
    (hwork : r - 1 ≤ 6 * c * (P * D) ^ 2) :
    (r - 1 ≤ 6 * c * Pmax ^ 2 * D ^ 2) ∧
    (r - 1 ≤ 6 * c * P * (P * D ^ 2)) := by
  exact ⟨bounded_width_depth_floor r c P D Pmax hPle hwork,
    area_time_floor r c P D hwork⟩

/-- Alias for the required conjunctive statement `ECDLP.R1023.H3`. -/
theorem H3 (r c P D Pmax : Nat)
    (hr : 1 ≤ r)
    (hc : 1 ≤ c)
    (hP : 1 ≤ P)
    (hD : 1 ≤ D)
    (hPle : P ≤ Pmax)
    (hwork : r - 1 ≤ 6 * c * (P * D) ^ 2) :
    (r - 1 ≤ 6 * c * Pmax ^ 2 * D ^ 2) ∧
    (r - 1 ≤ 6 * c * P * (P * D ^ 2)) :=
  H3_proof r c P D Pmax hr hc hP hD hPle hwork

/-- Compatibility alias `main`. -/
theorem main (r c P D Pmax : Nat)
    (hr : 1 ≤ r)
    (hc : 1 ≤ c)
    (hP : 1 ≤ P)
    (hD : 1 ≤ D)
    (hPle : P ≤ Pmax)
    (hwork : r - 1 ≤ 6 * c * (P * D) ^ 2) :
    (r - 1 ≤ 6 * c * Pmax ^ 2 * D ^ 2) ∧
    (r - 1 ≤ 6 * c * P * (P * D ^ 2)) :=
  H3_proof r c P D Pmax hr hc hP hD hPle hwork

/-- Verified bundle alias `ECDLP.R1023.R1023_verified`. -/
theorem R1023_verified (r c P D Pmax : Nat)
    (hr : 1 ≤ r)
    (hc : 1 ≤ c)
    (hP : 1 ≤ P)
    (hD : 1 ≤ D)
    (hPle : P ≤ Pmax)
    (hwork : r - 1 ≤ 6 * c * (P * D) ^ 2) :
    (r - 1 ≤ 6 * c * Pmax ^ 2 * D ^ 2) ∧
    (r - 1 ≤ 6 * c * P * (P * D ^ 2)) :=
  H3_proof r c P D Pmax hr hc hP hD hPle hwork

/-- Unit-width specialization (`P = 1`): the depth floor is the original
sequential `G_6`-quotient birthday floor `6 * c * D^2 >= r - 1`. -/
theorem serial_depth_floor (r c D : Nat)
    (hwork : r - 1 ≤ 6 * c * (1 * D) ^ 2) :
    r - 1 ≤ 6 * c * 1 * (1 * D ^ 2) := by
  simpa using area_time_floor r c 1 D (by simpa using hwork)

/-- Exact square-root depth corollary in `Real`: from the bounded-width
depth floor one gets `D >= sqrt((r - 1) / (6 c P_max^2))`, ruling out
`o(sqrt(r))` depth for fixed `P_max` and fixed `c`. -/
theorem depth_lower_bound_real (r c Pmax D : Nat)
    (hr : 1 ≤ r) (hc : 1 ≤ c) (hPmax : 1 ≤ Pmax)
    (hfloor : (r - 1 : ℝ) ≤ 6 * (c : ℝ) * (Pmax : ℝ) ^ 2 * (D : ℝ) ^ 2) :
    Real.sqrt ((r - 1 : ℝ) / (6 * (c : ℝ) * (Pmax : ℝ) ^ 2)) ≤ (D : ℝ) := by
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hPpos : (0 : ℝ) < (Pmax : ℝ) := by exact_mod_cast (show 0 < Pmax by omega)
  have hpos : (0 : ℝ) < 6 * (c : ℝ) * (Pmax : ℝ) ^ 2 := by
    have h6 : (0 : ℝ) < 6 := by norm_num
    positivity
  have hsq : ((D : ℝ)) ^ 2 ≥ (r - 1 : ℝ) / (6 * (c : ℝ) * (Pmax : ℝ) ^ 2) := by
    rw [ge_iff_le, div_le_iff₀ hpos]
    nlinarith [hfloor]
  have hDnonneg : (0 : ℝ) ≤ (D : ℝ) := by positivity
  calc
    Real.sqrt ((r - 1 : ℝ) / (6 * (c : ℝ) * (Pmax : ℝ) ^ 2))
        ≤ Real.sqrt (((D : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (D : ℝ) := by rw [Real.sqrt_sq hDnonneg]

/-- Named wrapper recording the goal statement of R1023 Step 3. -/
theorem main_goal_proved (r c P D Pmax : Nat)
    (hr : 1 ≤ r)
    (hc : 1 ≤ c)
    (hP : 1 ≤ P)
    (hD : 1 ≤ D)
    (hPle : P ≤ Pmax)
    (hwork : r - 1 ≤ 6 * c * (P * D) ^ 2) :
    (r - 1 ≤ 6 * c * Pmax ^ 2 * D ^ 2) ∧
    (r - 1 ≤ 6 * c * P * (P * D ^ 2)) :=
  H3_proof r c P D Pmax hr hc hP hD hPle hwork

end R1023
end ECDLP

-- Root-level compatibility aliases matching the task names.
theorem ECDLP_R1023_H3_proof (r c P D Pmax : Nat)
    (hr : 1 ≤ r) (hc : 1 ≤ c) (hP : 1 ≤ P) (hD : 1 ≤ D)
    (hPle : P ≤ Pmax) (hwork : r - 1 ≤ 6 * c * (P * D) ^ 2) :
    (r - 1 ≤ 6 * c * Pmax ^ 2 * D ^ 2) ∧
    (r - 1 ≤ 6 * c * P * (P * D ^ 2)) :=
  ECDLP.R1023.H3_proof r c P D Pmax hr hc hP hD hPle hwork

theorem ECDLP_R1023_H3 (r c P D Pmax : Nat)
    (hr : 1 ≤ r) (hc : 1 ≤ c) (hP : 1 ≤ P) (hD : 1 ≤ D)
    (hPle : P ≤ Pmax) (hwork : r - 1 ≤ 6 * c * (P * D) ^ 2) :
    (r - 1 ≤ 6 * c * Pmax ^ 2 * D ^ 2) ∧
    (r - 1 ≤ 6 * c * P * (P * D ^ 2)) :=
  ECDLP.R1023.H3 r c P D Pmax hr hc hP hD hPle hwork

theorem ECDLP_R1023_R1023_verified (r c P D Pmax : Nat)
    (hr : 1 ≤ r) (hc : 1 ≤ c) (hP : 1 ≤ P) (hD : 1 ≤ D)
    (hPle : P ≤ Pmax) (hwork : r - 1 ≤ 6 * c * (P * D) ^ 2) :
    (r - 1 ≤ 6 * c * Pmax ^ 2 * D ^ 2) ∧
    (r - 1 ≤ 6 * c * P * (P * D ^ 2)) :=
  ECDLP.R1023.R1023_verified r c P D Pmax hr hc hP hD hPle hwork
