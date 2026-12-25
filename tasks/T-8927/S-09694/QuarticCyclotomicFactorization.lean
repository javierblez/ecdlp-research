import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.ZMod.Defs

namespace QuarticCyclotomicFactorization

/-- Core quartic cyclotomic factorization over any commutative ring:
    `x^4 + x^2 + 1 = (x^2 + x + 1) * (x^2 - x + 1)` (i.e. `Phi_3(x) * Phi_6(x)`). -/
theorem quartic_cyclotomic_factorization {R : Type*} [CommRing R] (x : R) :
    x ^ 4 + x ^ 2 + 1 = (x ^ 2 + x + 1) * (x ^ 2 - x + 1) := by
  ring

/-- Difference-of-squares form explaining the factorization:
    `x^4 + x^2 + 1 = (x^2 + 1)^2 - x^2`. -/
theorem quartic_cyclotomic_diff_sq {R : Type*} [CommRing R] (x : R) :
    x ^ 4 + x ^ 2 + 1 = (x ^ 2 + 1) ^ 2 - x ^ 2 := by
  ring

/-- Homogeneous bivariate quartic cyclotomic identity over any commutative ring:
    `x^4 + x^2 * y^2 + y^4 = (x^2 + x * y + y^2) * (x^2 - x * y + y^2)`. -/
theorem quartic_cyclotomic_homogeneous {R : Type*} [CommRing R] (x y : R) :
    x ^ 4 + x ^ 2 * y ^ 2 + y ^ 4 = (x ^ 2 + x * y + y ^ 2) * (x ^ 2 - x * y + y ^ 2) := by
  ring

/-- Complete sixth-power cyclotomic companion over any commutative ring:
    `x^6 - 1 = (x - 1) * (x + 1) * (x^2 + x + 1) * (x^2 - x + 1)`. -/
theorem sixth_power_cyclotomic_factorization {R : Type*} [CommRing R] (x : R) :
    x ^ 6 - 1 = (x - 1) * (x + 1) * (x ^ 2 + x + 1) * (x ^ 2 - x + 1) := by
  ring

/-- Sign-involution swaps the two quadratic factors `Phi_3(x)` and `Phi_6(x)`. -/
theorem quartic_cyclotomic_neg_swap {R : Type*} [CommRing R] (x : R) :
    ((-x) ^ 2 + (-x) + 1 = x ^ 2 - x + 1) ∧ ((-x) ^ 2 - (-x) + 1 = x ^ 2 + x + 1) := by
  constructor <;> ring

/-- Divisibility of `x^4 + x^2 + 1` by both quadratic factors over any commutative ring. -/
theorem quartic_cyclotomic_dvd {R : Type*} [CommRing R] (x : R) :
    ((x ^ 2 + x + 1) ∣ (x ^ 4 + x ^ 2 + 1)) ∧ ((x ^ 2 - x + 1) ∣ (x ^ 4 + x ^ 2 + 1)) := by
  constructor
  · exact ⟨x ^ 2 - x + 1, quartic_cyclotomic_factorization x⟩
  · refine ⟨x ^ 2 + x + 1, ?_⟩
    ring

/-- Over the integers, both quadratic factors are strictly positive for all `x : Int`. -/
theorem quartic_cyclotomic_factors_pos_int (x : Int) :
    0 < x ^ 2 + x + 1 ∧ 0 < x ^ 2 - x + 1 := by
  have h1 : 0 ≤ (2 * x + 1) ^ 2 := sq_nonneg (2 * x + 1)
  have h2 : 0 ≤ (2 * x - 1) ^ 2 := sq_nonneg (2 * x - 1)
  constructor <;> nlinarith

/-- Over the integers, when `|x| >= 2` (i.e. `x <= -2` or `2 <= x`), both factors are at least 3,
    yielding a nontrivial factorization of `x^4 + x^2 + 1`. -/
theorem quartic_cyclotomic_nontrivial_int (x : Int) (hx : x ≤ -2 ∨ 2 ≤ x) :
    3 ≤ x ^ 2 + x + 1 ∧ 3 ≤ x ^ 2 - x + 1 := by
  rcases hx with hle | hge
  · constructor <;> nlinarith
  · constructor <;> nlinarith

/-- Modular specialization to `ZMod n` for every natural modulus `n`. -/
theorem quartic_cyclotomic_zmod (n : Nat) (x : ZMod n) :
    x ^ 4 + x ^ 2 + 1 = (x ^ 2 + x + 1) * (x ^ 2 - x + 1) := by
  exact quartic_cyclotomic_factorization x

end QuarticCyclotomicFactorization
