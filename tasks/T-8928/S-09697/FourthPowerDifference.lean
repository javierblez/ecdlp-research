import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.ZMod.Defs

namespace FourthPowerDifference

/-- Core difference of fourth powers factorization over any commutative ring:
    `a^4 - b^4 = (a - b) * (a + b) * (a^2 + b^2)`. -/
theorem fourth_power_diff_factorization {R : Type*} [CommRing R] (a b : R) :
    a ^ 4 - b ^ 4 = (a - b) * (a + b) * (a ^ 2 + b ^ 2) := by
  ring

/-- Intermediate difference-of-squares form:
    `a^4 - b^4 = (a^2 - b^2) * (a^2 + b^2)`. -/
theorem fourth_power_diff_sq_split {R : Type*} [CommRing R] (a b : R) :
    a ^ 4 - b ^ 4 = (a ^ 2 - b ^ 2) * (a ^ 2 + b ^ 2) := by
  ring

/-- Cyclotomic specialization `b = 1`:
    `a^4 - 1 = (a - 1) * (a + 1) * (a^2 + 1)` (`Phi_1 * Phi_2 * Phi_4`). -/
theorem fourth_power_minus_one {R : Type*} [CommRing R] (a : R) :
    a ^ 4 - 1 = (a - 1) * (a + 1) * (a ^ 2 + 1) := by
  ring

/-- Swap antisymmetry: `b^4 - a^4 = -(a^4 - b^4)`. -/
theorem fourth_power_diff_antisymm {R : Type*} [CommRing R] (a b : R) :
    b ^ 4 - a ^ 4 = -(a ^ 4 - b ^ 4) := by
  ring

/-- Sign invariance: `(-a)^4 - (-b)^4 = a^4 - b^4`. -/
theorem fourth_power_diff_neg_inv {R : Type*} [CommRing R] (a b : R) :
    (-a) ^ 4 - (-b) ^ 4 = a ^ 4 - b ^ 4 := by
  ring

/-- Homogeneous degree-4 scaling over any commutative ring. -/
theorem fourth_power_diff_scale {R : Type*} [CommRing R] (c a b : R) :
    (c * a) ^ 4 - (c * b) ^ 4 = c ^ 4 * (a ^ 4 - b ^ 4) := by
  ring

/-- Divisibility of `a^4 - b^4` by each of the three factors `(a - b)`, `(a + b)`, and `(a^2 + b^2)`. -/
theorem fourth_power_diff_dvd {R : Type*} [CommRing R] (a b : R) :
    ((a - b) ∣ (a ^ 4 - b ^ 4)) ∧
    ((a + b) ∣ (a ^ 4 - b ^ 4)) ∧
    ((a ^ 2 + b ^ 2) ∣ (a ^ 4 - b ^ 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(a + b) * (a ^ 2 + b ^ 2), ?_⟩
    ring
  · refine ⟨(a - b) * (a ^ 2 + b ^ 2), ?_⟩
    ring
  · refine ⟨(a - b) * (a + b), ?_⟩
    ring

/-- Over the integers, `a^4 - b^4 = 0` if and only if `a = b` or `a = -b`. -/
theorem fourth_power_diff_eq_zero_iff_int (a b : Int) :
    a ^ 4 - b ^ 4 = 0 ↔ a = b ∨ a = -b := by
  constructor
  · intro h
    have hfac : (a - b) * (a + b) * (a ^ 2 + b ^ 2) = 0 := by
      rw [← fourth_power_diff_factorization]
      exact h
    rcases mul_eq_zero.mp hfac with hab | hsq
    · rcases mul_eq_zero.mp hab with hsub | hadd
      · left
        linarith
      · right
        linarith
    · have ha : a = 0 := by nlinarith
      have hb : b = 0 := by nlinarith
      left
      omega
  · rintro (rfl | rfl)
    · ring
    · ring

/-- Modular specialization to `ZMod n` for every natural modulus `n`. -/
theorem fourth_power_diff_zmod (n : Nat) (a b : ZMod n) :
    a ^ 4 - b ^ 4 = (a - b) * (a + b) * (a ^ 2 + b ^ 2) := by
  exact fourth_power_diff_factorization a b

end FourthPowerDifference
