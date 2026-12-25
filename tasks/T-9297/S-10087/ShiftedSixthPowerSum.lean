import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ECDLP.ShiftedSixthPowerSum

section CommRingIdentities

variable {R : Type*} [CommRing R]

/-- Shifted sixth-power sum identity over any commutative ring `R`:
`(x + y)^6 + (x - y)^6 = 2 * (x^6 + 15 * x^4 * y^2 + 15 * x^2 * y^4 + y^6)`. -/
theorem shifted_sixth_power_sum (x y : R) :
    (x + y) ^ 6 + (x - y) ^ 6 =
      2 * (x ^ 6 + 15 * x ^ 4 * y ^ 2 + 15 * x ^ 2 * y ^ 4 + y ^ 6) := by
  ring

/-- Factorization of the sextic factor by `x^2 + y^2`:
`x^6 + 15*x^4*y^2 + 15*x^2*y^4 + y^6 = (x^2 + y^2) * (x^4 + 14*x^2*y^2 + y^4)`. -/
theorem sextic_factorization (x y : R) :
    x ^ 6 + 15 * x ^ 4 * y ^ 2 + 15 * x ^ 2 * y ^ 4 + y ^ 6 =
      (x ^ 2 + y ^ 2) * (x ^ 4 + 14 * x ^ 2 * y ^ 2 + y ^ 4) := by
  ring

/-- Factored form via sum of cubes of squares `a^6 + b^6 = (a^2 + b^2)(a^4 - a^2 b^2 + b^4)`
at `a = x + y`, `b = x - y`. -/
theorem shifted_sixth_power_sum_factored (x y : R) :
    (x + y) ^ 6 + (x - y) ^ 6 =
      2 * (x ^ 2 + y ^ 2) * (x ^ 4 + 14 * x ^ 2 * y ^ 2 + y ^ 4) := by
  ring

/-- Expanded binomial form showing cancellation of all odd-degree cross terms. -/
theorem shifted_sixth_power_sum_expanded (x y : R) :
    (x + y) ^ 6 + (x - y) ^ 6 =
      2 * x ^ 6 + 30 * x ^ 4 * y ^ 2 + 30 * x ^ 2 * y ^ 4 + 2 * y ^ 6 := by
  ring

/-- Symmetry under swapping `x` and `y`. -/
theorem shifted_sixth_power_sum_swap (x y : R) :
    (y + x) ^ 6 + (y - x) ^ 6 = (x + y) ^ 6 + (x - y) ^ 6 := by
  ring

/-- Evenness in each variable separately. -/
theorem shifted_sixth_power_sum_neg_left (x y : R) :
    (-x + y) ^ 6 + (-x - y) ^ 6 = (x + y) ^ 6 + (x - y) ^ 6 := by
  ring

theorem shifted_sixth_power_sum_neg_right (x y : R) :
    (x + -y) ^ 6 + (x - -y) ^ 6 = (x + y) ^ 6 + (x - y) ^ 6 := by
  ring

/-- Degree-6 homogeneity under simultaneous scaling by `c`. -/
theorem shifted_sixth_power_sum_scale (c x y : R) :
    (c * x + c * y) ^ 6 + (c * x - c * y) ^ 6 =
      c ^ 6 * ((x + y) ^ 6 + (x - y) ^ 6) := by
  ring

/-- Divisibility by `2 * (x^2 + y^2)` in any commutative ring. -/
theorem shifted_sixth_power_sum_dvd (x y : R) :
    2 * (x ^ 2 + y ^ 2) ∣ (x + y) ^ 6 + (x - y) ^ 6 :=
  ⟨x ^ 4 + 14 * x ^ 2 * y ^ 2 + y ^ 4, shifted_sixth_power_sum_factored x y⟩

end CommRingIdentities

/-- Specialization to modular arithmetic rings `ZMod n`. -/
theorem shifted_sixth_power_sum_zmod (n : ℕ) (x y : ZMod n) :
    (x + y) ^ 6 + (x - y) ^ 6 =
      2 * (x ^ 6 + 15 * x ^ 4 * y ^ 2 + 15 * x ^ 2 * y ^ 4 + y ^ 6) :=
  shifted_sixth_power_sum x y

end ECDLP.ShiftedSixthPowerSum
