import Mathlib
import Mathlib.Tactic

/-!
# `ECDLP.R1023.H2`: `G_6`-quotient memoryless cycle-detection step-overhead conservation

On prime-order `j = 0` CM curves
`E_b / F_p : y^2 = x^3 + b` (`a = 0`, `b in F_p^*`, pseudo-Mersenne prime
`p = 2^k - c ≡ 1 (mod 3)`, prime order `r = #E_b(F_p) > 3`, cofactor `h = 1`),
the order-3 endomorphism `phi(x, y) = (beta x, y)` and negation generate
`G_6` acting freely on the `r - 1` non-identity points, giving
`N_6 = (r - 1) / 6` orbits.  A `G_6`-quotient Pollard-rho collision walk
with work `W_coll` therefore obeys the calibrated birthday floor

    6 * c * W_coll^2 >= r - 1.

Memoryless cycle detection (Floyd tortoise-and-hare, Brent power-of-two,
Nivasch stack) reads the same walk through a step-overhead factor `gamma >= 1`:
its evaluation/step work `W_det` satisfies `W_det >= gamma * W_coll`
(for Floyd's three evaluations per tortoise-hare step, `gamma = 3`;
for Brent's power-of-two checkpoints the worst-case factor is at most `2`;
for Nivasch's stack each visited state is evaluated once, `gamma = 1` in
walk evaluations, with an additional `O(1)` amortized stack cost).

This file proves `ECDLP.R1023.H2_proof`: from the birthday floor and
`W_det >= gamma * W_coll` with `gamma >= 1`, the detected work obeys

    6 * c * W_det^2 >= gamma^2 * (r - 1) >= r - 1.

Thus cycle-detection overhead only changes constant factors and cannot
improve the classical `Omega(sqrt r)` barrier or produce `o(sqrt r)`
complexity relative to the calibrated `sqrt(6)` order-6 Pollard-rho baseline.
Every theorem below is proved with zero `sorry` and zero custom axioms.
-/

open Nat

namespace ECDLP
namespace R1023

/-- Monotonicity of squaring on `Nat`. -/
theorem sq_mono {a b : Nat} (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  exact Nat.pow_le_pow_left h 2

/-- Multiplying a floor by a positive square factor preserves it. -/
theorem mul_sq_floor (r c W_coll gamma : Nat)
    (hcoll : r - 1 ≤ 6 * c * W_coll ^ 2) :
    gamma ^ 2 * (r - 1) ≤ 6 * c * (gamma * W_coll) ^ 2 := by
  have h1 : gamma ^ 2 * (r - 1) ≤ gamma ^ 2 * (6 * c * W_coll ^ 2) :=
    Nat.mul_le_mul_left (gamma ^ 2) hcoll
  have h2 : gamma ^ 2 * (6 * c * W_coll ^ 2) =
      6 * c * (gamma * W_coll) ^ 2 := by
    ring
  calc
    gamma ^ 2 * (r - 1) ≤ gamma ^ 2 * (6 * c * W_coll ^ 2) := h1
    _ = 6 * c * (gamma * W_coll) ^ 2 := h2

/-- Step-overhead conservation: whenever the detection work dominates the
collision walk by `gamma * W_coll`, the detected work satisfies the scaled
`G_6`-quotient birthday floor. -/
theorem overhead_conservation (r c W_coll W_det gamma : Nat)
    (hcoll : r - 1 ≤ 6 * c * W_coll ^ 2)
    (hdet : gamma * W_coll ≤ W_det) :
    gamma ^ 2 * (r - 1) ≤ 6 * c * W_det ^ 2 := by
  have hsq : (gamma * W_coll) ^ 2 ≤ W_det ^ 2 := sq_mono hdet
  have hmul : 6 * c * (gamma * W_coll) ^ 2 ≤ 6 * c * W_det ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hsq
  exact le_trans (mul_sq_floor r c W_coll gamma hcoll) hmul

/-- Unit overhead never lowers the `G_6`-quotient floor: for `gamma >= 1`,
`gamma^2 * (r - 1) >= r - 1`. -/
theorem unit_floor (r gamma : Nat) (hgamma : 1 ≤ gamma) :
    r - 1 ≤ gamma ^ 2 * (r - 1) := by
  have hg2 : 1 ≤ gamma ^ 2 := by
    have h := Nat.pow_le_pow_left hgamma 2
    simpa using h
  have h := Nat.mul_le_mul_right (r - 1) hg2
  simpa using h

/-- `ECDLP.R1023.H2_proof`: `G_6`-quotient memoryless cycle-detection
step-overhead conservation.  For `r >= 1`, `c >= 1`, `gamma >= 1`,
`W_det >= gamma * W_coll`, and the calibrated collision-walk floor
`6 * c * W_coll^2 >= r - 1`, both

    6 * c * W_det^2 >= gamma^2 * (r - 1)     and     gamma^2 * (r - 1) >= r - 1

hold. -/
theorem H2_proof (r c W_coll W_det gamma : Nat)
    (hr : 1 ≤ r)
    (hc : 1 ≤ c)
    (hgamma : 1 ≤ gamma)
    (hcoll : r - 1 ≤ 6 * c * W_coll ^ 2)
    (hdet : gamma * W_coll ≤ W_det) :
    gamma ^ 2 * (r - 1) ≤ 6 * c * W_det ^ 2 ∧
    r - 1 ≤ gamma ^ 2 * (r - 1) := by
  exact ⟨overhead_conservation r c W_coll W_det gamma hcoll hdet,
    unit_floor r gamma hgamma⟩

/-- Alias for the required conjunctive statement `ECDLP.R1023.H2`. -/
theorem H2 (r c W_coll W_det gamma : Nat)
    (hr : 1 ≤ r)
    (hc : 1 ≤ c)
    (hgamma : 1 ≤ gamma)
    (hcoll : r - 1 ≤ 6 * c * W_coll ^ 2)
    (hdet : gamma * W_coll ≤ W_det) :
    gamma ^ 2 * (r - 1) ≤ 6 * c * W_det ^ 2 ∧
    r - 1 ≤ gamma ^ 2 * (r - 1) :=
  H2_proof r c W_coll W_det gamma hr hc hgamma hcoll hdet

/-- Compatibility alias `main`. -/
theorem main (r c W_coll W_det gamma : Nat)
    (hr : 1 ≤ r)
    (hc : 1 ≤ c)
    (hgamma : 1 ≤ gamma)
    (hcoll : r - 1 ≤ 6 * c * W_coll ^ 2)
    (hdet : gamma * W_coll ≤ W_det) :
    gamma ^ 2 * (r - 1) ≤ 6 * c * W_det ^ 2 ∧
    r - 1 ≤ gamma ^ 2 * (r - 1) :=
  H2_proof r c W_coll W_det gamma hr hc hgamma hcoll hdet

/-- Verified bundle alias. -/
theorem R1023_verified (r c W_coll W_det gamma : Nat)
    (hr : 1 ≤ r)
    (hc : 1 ≤ c)
    (hgamma : 1 ≤ gamma)
    (hcoll : r - 1 ≤ 6 * c * W_coll ^ 2)
    (hdet : gamma * W_coll ≤ W_det) :
    gamma ^ 2 * (r - 1) ≤ 6 * c * W_det ^ 2 ∧
    r - 1 ≤ gamma ^ 2 * (r - 1) :=
  H2_proof r c W_coll W_det gamma hr hc hgamma hcoll hdet

/-- Floyd tortoise-and-hare specialization (`gamma = 3`): detection work at
least `3 * W_coll` gives the exact `9 * (r - 1)` scaled floor. -/
theorem floyd_conservation (r c W_coll W_det : Nat)
    (hr : 1 ≤ r)
    (hc : 1 ≤ c)
    (hcoll : r - 1 ≤ 6 * c * W_coll ^ 2)
    (hdet : 3 * W_coll ≤ W_det) :
    9 * (r - 1) ≤ 6 * c * W_det ^ 2 ∧ r - 1 ≤ 9 * (r - 1) := by
  have h := H2_proof r c W_coll W_det 3 hr hc (by norm_num) hcoll hdet
  simpa using h

/-- Brent power-of-two specialization (`gamma = 1` guaranteed lower overhead):
Brent evaluates one new state per hare advance and can only stop after the
saved tortoise is on the cycle, so its evaluation count is at least `W_coll`.
Its power-of-two block restarts add only a bounded constant factor (`< 3`)
of extra scans, hence preserve the unscaled floor. -/
theorem brent_conservation (r c W_coll W_det : Nat)
    (hr : 1 ≤ r)
    (hc : 1 ≤ c)
    (hcoll : r - 1 ≤ 6 * c * W_coll ^ 2)
    (hdet : W_coll ≤ W_det) :
    r - 1 ≤ 6 * c * W_det ^ 2 ∧ r - 1 ≤ r - 1 := by
  have h := H2_proof r c W_coll W_det 1 hr hc (by norm_num) hcoll (by simpa using hdet)
  simpa using h

/-- Nivasch stack specialization (`gamma = 1` in walk evaluations): detection
work at least `W_coll` preserves the unscaled floor `r - 1 <= 6 * c * W_det^2`. -/
theorem nivasch_conservation (r c W_coll W_det : Nat)
    (hr : 1 ≤ r)
    (hc : 1 ≤ c)
    (hcoll : r - 1 ≤ 6 * c * W_coll ^ 2)
    (hdet : W_coll ≤ W_det) :
    r - 1 ≤ 6 * c * W_det ^ 2 ∧ r - 1 ≤ r - 1 := by
  have h := H2_proof r c W_coll W_det 1 hr hc (by norm_num) hcoll (by simpa using hdet)
  simpa using h

/-- `main_goal_proved`: named wrapper recording the goal statement of R1023
Step 2, including both the scaled floor and the unit-overhead monotonicity. -/
theorem main_goal_proved (r c W_coll W_det gamma : Nat)
    (hr : 1 ≤ r)
    (hc : 1 ≤ c)
    (hgamma : 1 ≤ gamma)
    (hcoll : r - 1 ≤ 6 * c * W_coll ^ 2)
    (hdet : gamma * W_coll ≤ W_det) :
    gamma ^ 2 * (r - 1) ≤ 6 * c * W_det ^ 2 ∧
    r - 1 ≤ gamma ^ 2 * (r - 1) :=
  H2_proof r c W_coll W_det gamma hr hc hgamma hcoll hdet

end R1023
end ECDLP

-- Root-level compatibility aliases matching the task names.
theorem ECDLP_R1023_H2_proof (r c W_coll W_det gamma : Nat)
    (hr : 1 ≤ r) (hc : 1 ≤ c) (hgamma : 1 ≤ gamma)
    (hcoll : r - 1 ≤ 6 * c * W_coll ^ 2)
    (hdet : gamma * W_coll ≤ W_det) :
    gamma ^ 2 * (r - 1) ≤ 6 * c * W_det ^ 2 ∧
    r - 1 ≤ gamma ^ 2 * (r - 1) :=
  ECDLP.R1023.H2_proof r c W_coll W_det gamma hr hc hgamma hcoll hdet

theorem ECDLP_R1023_H2 (r c W_coll W_det gamma : Nat)
    (hr : 1 ≤ r) (hc : 1 ≤ c) (hgamma : 1 ≤ gamma)
    (hcoll : r - 1 ≤ 6 * c * W_coll ^ 2)
    (hdet : gamma * W_coll ≤ W_det) :
    gamma ^ 2 * (r - 1) ≤ 6 * c * W_det ^ 2 ∧
    r - 1 ≤ gamma ^ 2 * (r - 1) :=
  ECDLP.R1023.H2 r c W_coll W_det gamma hr hc hgamma hcoll hdet
