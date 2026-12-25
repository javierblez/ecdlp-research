import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ECDLP.ShiftedSixthPowerDiff

section CommRingIdentities

variable {R : Type*} [CommRing R]

/-- Shifted sixth-power difference identity over any commutative ring:
`(x + y)^6 - (x - y)^6 = 4 * x * y * (3 * x^4 + 10 * x^2 * y^2 + 3 * y^4)`. -/
theorem shifted_sixth_power_diff (x y : R) :
    (x + y) ^ 6 - (x - y) ^ 6 =
      4 * x * y * (3 * x ^ 4 + 10 * x ^ 2 * y ^ 2 + 3 * y ^ 4) := by
  ring

/-- Complete factorization of the quartic factor `3*x^4 + 10*x^2*y^2 + 3*y^4`
into `(x^2 + 3*y^2) * (3*x^2 + y^2)`. -/
theorem quartic_factorization (x y : R) :
    3 * x ^ 4 + 10 * x ^ 2 * y ^ 2 + 3 * y ^ 4 =
      (x ^ 2 + 3 * y ^ 2) * (3 * x ^ 2 + y ^ 2) := by
  ring

/-- Factored form via difference of squares of cubes:
`(x + y)^6 - (x - y)^6 = (2*x*(x^2 + 3*y^2)) * (2*y*(3*x^2 + y^2))`. -/
theorem shifted_sixth_power_diff_factored (x y : R) :
    (x + y) ^ 6 - (x - y) ^ 6 =
      4 * x * y * (x ^ 2 + 3 * y ^ 2) * (3 * x ^ 2 + y ^ 2) := by
  ring

/-- Expanded binomial form showing cancellation of all even-degree cross terms. -/
theorem shifted_sixth_power_diff_expanded (x y : R) :
    (x + y) ^ 6 - (x - y) ^ 6 =
      12 * x ^ 5 * y + 40 * x ^ 3 * y ^ 3 + 12 * x * y ^ 5 := by
  ring

/-- Decomposition via difference of cubes of squares `a^6 - b^6 = (a^2 - b^2)(a^4 + a^2 b^2 + b^4)`
at `a = x + y`, `b = x - y`. -/
theorem shifted_sixth_power_diff_via_squares (x y : R) :
    (x + y) ^ 6 - (x - y) ^ 6 =
      4 * x * y * ((x + y) ^ 4 + (x + y) ^ 2 * (x - y) ^ 2 + (x - y) ^ 4) := by
  ring

/-- Symmetry under swapping `x` and `y`. -/
theorem shifted_sixth_power_diff_swap (x y : R) :
    (y + x) ^ 6 - (y - x) ^ 6 = (x + y) ^ 6 - (x - y) ^ 6 := by
  ring

/-- Oddness in each variable separately. -/
theorem shifted_sixth_power_diff_neg_left (x y : R) :
    (-x + y) ^ 6 - (-x - y) ^ 6 = -((x + y) ^ 6 - (x - y) ^ 6) := by
  ring

theorem shifted_sixth_power_diff_neg_right (x y : R) :
    (x + -y) ^ 6 - (x - -y) ^ 6 = -((x + y) ^ 6 - (x - y) ^ 6) := by
  ring

/-- Degree-6 homogeneity under simultaneous scaling by `c`. -/
theorem shifted_sixth_power_diff_scale (c x y : R) :
    (c * x + c * y) ^ 6 - (c * x - c * y) ^ 6 =
      c ^ 6 * ((x + y) ^ 6 - (x - y) ^ 6) := by
  ring

/-- Divisibility by `4 * x * y` in any commutative ring. -/
theorem shifted_sixth_power_diff_dvd (x y : R) :
    4 * x * y ∣ (x + y) ^ 6 - (x - y) ^ 6 :=
  ⟨3 * x ^ 4 + 10 * x ^ 2 * y ^ 2 + 3 * y ^ 4, shifted_sixth_power_diff x y⟩

end CommRingIdentities

/-- Specialization to modular arithmetic rings `ZMod n`. -/
theorem shifted_sixth_power_diff_zmod (n : ℕ) (x y : ZMod n) :
    (x + y) ^ 6 - (x - y) ^ 6 =
      4 * x * y * (3 * x ^ 4 + 10 * x ^ 2 * y ^ 2 + 3 * y ^ 4) :=
  shifted_sixth_power_diff x y

end ECDLP.ShiftedSixthPowerDiff
