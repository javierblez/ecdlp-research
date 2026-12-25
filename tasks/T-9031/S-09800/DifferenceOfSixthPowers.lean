import Mathlib.Tactic

/-!
# T-9031: Difference of Sixth Powers Factorization

Standalone Lean 4 + Mathlib formalization over any commutative ring `R`
(zero `sorry`, standard axioms only, no `native_decide`, `#` commands,
attributes, or custom syntax) proving:

  `a ^ 6 - b ^ 6 = (a - b) * (a + b) * (a ^ 2 + a * b + b ^ 2) * (a ^ 2 - a * b + b ^ 2)`

together with its intermediate square/cube factorizations, cyclotomic
specialization `b = 1`, sign symmetries, and divisibility corollaries.
-/

namespace ECDLP.SixthPowers

/-- Main factorization of the difference of sixth powers over any commutative ring. -/
theorem diff_sixth_powers {R : Type*} [CommRing R] (a b : R) :
    a ^ 6 - b ^ 6 =
      (a - b) * (a + b) * (a ^ 2 + a * b + b ^ 2) * (a ^ 2 - a * b + b ^ 2) := by
  ring

/-- Intermediate difference-of-squares decomposition into difference and sum of cubes. -/
theorem diff_sixth_as_cubes {R : Type*} [CommRing R] (a b : R) :
    a ^ 6 - b ^ 6 = (a ^ 3 - b ^ 3) * (a ^ 3 + b ^ 3) := by
  ring

/-- Intermediate difference-of-cubes decomposition in squares. -/
theorem diff_sixth_as_squares {R : Type*} [CommRing R] (a b : R) :
    a ^ 6 - b ^ 6 = (a ^ 2 - b ^ 2) * (a ^ 4 + a ^ 2 * b ^ 2 + b ^ 4) := by
  ring

/-- Univariable cyclotomic specialization `b = 1`: `a^6 - 1 = Phi_1 * Phi_2 * Phi_3 * Phi_6`. -/
theorem diff_sixth_one {R : Type*} [CommRing R] (a : R) :
    a ^ 6 - 1 = (a - 1) * (a + 1) * (a ^ 2 + a + 1) * (a ^ 2 - a + 1) := by
  ring

/-- Antisymmetry under swapping `a` and `b`. -/
theorem diff_sixth_swap {R : Type*} [CommRing R] (a b : R) :
    b ^ 6 - a ^ 6 = -(a ^ 6 - b ^ 6) := by
  ring

/-- Invariance under simultaneous negation `(a, b) ↦ (-a, -b)`. -/
theorem diff_sixth_neg {R : Type*} [CommRing R] (a b : R) :
    (-a) ^ 6 - (-b) ^ 6 = a ^ 6 - b ^ 6 := by
  ring

/-- Divisibility by the linear factor `a - b`. -/
theorem sub_dvd_diff_sixth {R : Type*} [CommRing R] (a b : R) :
    (a - b) ∣ (a ^ 6 - b ^ 6) := by
  refine ⟨(a + b) * (a ^ 2 + a * b + b ^ 2) * (a ^ 2 - a * b + b ^ 2), ?_⟩
  ring

/-- Divisibility by the quadratic cyclotomic factor `a^2 - a*b + b^2`. -/
theorem phi6_dvd_diff_sixth {R : Type*} [CommRing R] (a b : R) :
    (a ^ 2 - a * b + b ^ 2) ∣ (a ^ 6 - b ^ 6) := by
  refine ⟨(a - b) * (a + b) * (a ^ 2 + a * b + b ^ 2), ?_⟩
  ring

end ECDLP.SixthPowers
