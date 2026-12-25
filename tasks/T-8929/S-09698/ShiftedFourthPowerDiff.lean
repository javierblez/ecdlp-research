import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.ZMod.Defs

namespace ShiftedFourthPowerDiff

/-- Core shifted fourth-power difference identity over any commutative ring:
    `(x + y)^4 - (x - y)^4 = 8 * x * y * (x^2 + y^2)`. -/
theorem shifted_fourth_power_diff {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ 4 - (x - y) ^ 4 = 8 * x * y * (x ^ 2 + y ^ 2) := by
  ring

/-- Companion shifted fourth-power sum identity over any commutative ring:
    `(x + y)^4 + (x - y)^4 = 2 * (x^4 + 6 * x^2 * y^2 + y^4)`. -/
theorem shifted_fourth_power_sum {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ 4 + (x - y) ^ 4 = 2 * (x ^ 4 + 6 * x ^ 2 * y ^ 2 + y ^ 4) := by
  ring

/-- Swap symmetry in `(x, y)`: `(y + x)^4 - (y - x)^4 = (x + y)^4 - (x - y)^4`. -/
theorem shifted_fourth_power_diff_swap {R : Type*} [CommRing R] (x y : R) :
    (y + x) ^ 4 - (y - x) ^ 4 = (x + y) ^ 4 - (x - y) ^ 4 := by
  ring

/-- Oddness under negation of either variable. -/
theorem shifted_fourth_power_diff_neg {R : Type*} [CommRing R] (x y : R) :
    ((-x + y) ^ 4 - (-x - y) ^ 4 = -((x + y) ^ 4 - (x - y) ^ 4)) ∧
    ((x + (-y)) ^ 4 - (x - (-y)) ^ 4 = -((x + y) ^ 4 - (x - y) ^ 4)) := by
  constructor <;> ring

/-- Homogeneous degree-4 scaling over any commutative ring. -/
theorem shifted_fourth_power_diff_scale {R : Type*} [CommRing R] (c x y : R) :
    (c * x + c * y) ^ 4 - (c * x - c * y) ^ 4 = c ^ 4 * ((x + y) ^ 4 - (x - y) ^ 4) := by
  ring

/-- Divisibility of `(x + y)^4 - (x - y)^4` by `8`, `x`, `y`, and `x^2 + y^2`. -/
theorem shifted_fourth_power_diff_dvd {R : Type*} [CommRing R] (x y : R) :
    ((8 : R) ∣ ((x + y) ^ 4 - (x - y) ^ 4)) ∧
    (x ∣ ((x + y) ^ 4 - (x - y) ^ 4)) ∧
    (y ∣ ((x + y) ^ 4 - (x - y) ^ 4)) ∧
    ((x ^ 2 + y ^ 2) ∣ ((x + y) ^ 4 - (x - y) ^ 4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨x * y * (x ^ 2 + y ^ 2), ?_⟩
    ring
  · refine ⟨8 * y * (x ^ 2 + y ^ 2), ?_⟩
    ring
  · refine ⟨8 * x * (x ^ 2 + y ^ 2), ?_⟩
    ring
  · refine ⟨8 * x * y, ?_⟩
    ring

/-- Over the integers, `(x + y)^4 - (x - y)^4 = 0` if and only if `x = 0` or `y = 0`. -/
theorem shifted_fourth_power_diff_eq_zero_iff_int (x y : Int) :
    (x + y) ^ 4 - (x - y) ^ 4 = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    have hfac : (8 * x * y) * (x ^ 2 + y ^ 2) = 0 := by
      have h' : 8 * x * y * (x ^ 2 + y ^ 2) = 0 := by
        rw [← shifted_fourth_power_diff]
        exact h
      exact h'
    rcases mul_eq_zero.mp hfac with hxy | hsq
    · rcases mul_eq_zero.mp hxy with h8x | hy
      · rcases mul_eq_zero.mp h8x with h8 | hx
        · omega
        · exact Or.inl hx
      · exact Or.inr hy
    · have hx : x = 0 := by nlinarith
      exact Or.inl hx
  · rintro (rfl | rfl)
    · ring
    · ring

/-- Modular specialization to `ZMod n` for every natural modulus `n`. -/
theorem shifted_fourth_power_diff_zmod (n : Nat) (x y : ZMod n) :
    (x + y) ^ 4 - (x - y) ^ 4 = 8 * x * y * (x ^ 2 + y ^ 2) := by
  exact shifted_fourth_power_diff x y

end ShiftedFourthPowerDiff
