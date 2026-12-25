import Mathlib.Tactic

namespace FifthPowerFactorizations

theorem fifth_power_sub {R : Type*} [CommRing R] (a b : R) :
    a ^ 5 - b ^ 5 =
      (a - b) * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) := by
  ring

theorem fifth_power_add {R : Type*} [CommRing R] (a b : R) :
    a ^ 5 + b ^ 5 =
      (a + b) * (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4) := by
  ring

theorem fifth_power_both {R : Type*} [CommRing R] (a b : R) :
    a ^ 5 - b ^ 5 =
      (a - b) * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) ∧
    a ^ 5 + b ^ 5 =
      (a + b) * (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4) :=
  ⟨fifth_power_sub a b, fifth_power_add a b⟩

theorem fifth_power_tenth_diff {R : Type*} [CommRing R] (a b : R) :
    a ^ 10 - b ^ 10 =
      (a - b) * (a + b) *
        (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) *
        (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4) := by
  ring

theorem fifth_root_of_unity_cyclotomic {R : Type*} [CommRing R] (a : R)
    (h : a ^ 4 + a ^ 3 + a ^ 2 + a + 1 = 0) : a ^ 5 = 1 := by
  linear_combination (a - 1) * h

theorem tenth_root_of_unity_cyclotomic {R : Type*} [CommRing R] (a : R)
    (h : a ^ 4 - a ^ 3 + a ^ 2 - a + 1 = 0) : a ^ 5 = -1 := by
  linear_combination (a + 1) * h

theorem fifth_power_sub_dvd {R : Type*} [CommRing R] (a b : R) :
    (a - b) ∣ (a ^ 5 - b ^ 5) :=
  ⟨a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4, fifth_power_sub a b⟩

theorem fifth_power_add_dvd {R : Type*} [CommRing R] (a b : R) :
    (a + b) ∣ (a ^ 5 + b ^ 5) :=
  ⟨a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4, fifth_power_add a b⟩

theorem fifth_power_int_quartic_nonneg (a b : ℤ) :
    0 ≤ a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 ∧
    0 ≤ a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4 := by
  constructor
  · nlinarith [sq_nonneg (2 * a ^ 2 + a * b), sq_nonneg (3 * a * b + 2 * b ^ 2), sq_nonneg (b ^ 2)]
  · nlinarith [sq_nonneg (2 * a ^ 2 - a * b), sq_nonneg (3 * a * b - 2 * b ^ 2), sq_nonneg (b ^ 2)]

end FifthPowerFactorizations
