import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ECDLP.CyclotomicPhi5Phi10

section CommRingIdentities

variable {R : Type*} [CommRing R]

/-- Cyclotomic factorization of `Φ_5(x^2) = x^8 + x^6 + x^4 + x^2 + 1` into
`Φ_5(x) * Φ_10(x) = (x^4 + x^3 + x^2 + x + 1) * (x^4 - x^3 + x^2 - x + 1)`
over any commutative ring `R`. -/
theorem phi5_sq_factorization (x : R) :
    x ^ 8 + x ^ 6 + x ^ 4 + x ^ 2 + 1 =
      (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) * (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) := by
  ring

/-- Difference-of-squares form underlying the factorization:
`x^8 + x^6 + x^4 + x^2 + 1 = (x^4 + x^2 + 1)^2 - (x^3 + x)^2`. -/
theorem phi5_sq_diff_squares (x : R) :
    x ^ 8 + x ^ 6 + x ^ 4 + x ^ 2 + 1 =
      (x ^ 4 + x ^ 2 + 1) ^ 2 - (x ^ 3 + x) ^ 2 := by
  ring

/-- Full factorization of `x^10 - 1` via `Φ_1, Φ_2, Φ_5, Φ_10`. -/
theorem tenth_power_sub_one_factorization (x : R) :
    x ^ 10 - 1 =
      (x - 1) * (x + 1) * (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) *
        (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) := by
  ring

/-- Companion relation `x^10 - 1 = (x^2 - 1) * (x^8 + x^6 + x^4 + x^2 + 1)`. -/
theorem tenth_power_sub_one_via_phi5_sq (x : R) :
    x ^ 10 - 1 = (x ^ 2 - 1) * (x ^ 8 + x ^ 6 + x ^ 4 + x ^ 2 + 1) := by
  ring

/-- Homogeneous two-variable generalization over any commutative ring `R`. -/
theorem phi5_sq_homogeneous (x y : R) :
    x ^ 8 + x ^ 6 * y ^ 2 + x ^ 4 * y ^ 4 + x ^ 2 * y ^ 6 + y ^ 8 =
      (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) *
        (x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4) := by
  ring

/-- Evenness of `x^8 + x^6 + x^4 + x^2 + 1` under negation `x ↦ -x`. -/
theorem phi5_sq_neg (x : R) :
    (-x) ^ 8 + (-x) ^ 6 + (-x) ^ 4 + (-x) ^ 2 + 1 =
      x ^ 8 + x ^ 6 + x ^ 4 + x ^ 2 + 1 := by
  ring

/-- Divisibility by both degree-four cyclotomic factors `Φ_5(x)` and `Φ_10(x)`. -/
theorem phi5_dvd_phi5_sq (x : R) :
    (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) ∣ (x ^ 8 + x ^ 6 + x ^ 4 + x ^ 2 + 1) :=
  ⟨x ^ 4 - x ^ 3 + x ^ 2 - x + 1, phi5_sq_factorization x⟩

theorem phi10_dvd_phi5_sq (x : R) :
    (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) ∣ (x ^ 8 + x ^ 6 + x ^ 4 + x ^ 2 + 1) := by
  refine ⟨x ^ 4 + x ^ 3 + x ^ 2 + x + 1, ?_⟩
  rw [phi5_sq_factorization x, mul_comm]

end CommRingIdentities

/-- Specialization to modular arithmetic rings `ZMod m`. -/
theorem phi5_sq_factorization_zmod (m : ℕ) (x : ZMod m) :
    x ^ 8 + x ^ 6 + x ^ 4 + x ^ 2 + 1 =
      (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) * (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) :=
  phi5_sq_factorization x

end ECDLP.CyclotomicPhi5Phi10
