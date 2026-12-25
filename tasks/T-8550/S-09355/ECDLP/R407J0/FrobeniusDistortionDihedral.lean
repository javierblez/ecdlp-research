import Mathlib.Tactic

namespace ECDLP.R407J0

/-- From omega^2 + omega + 1 = 0, omega^2 = -omega - 1 over any CommRing. -/
theorem omega_sq {R : Type*} [CommRing R] (ω : R) (hω : ω ^ 2 + ω + 1 = 0) :
    ω ^ 2 = -ω - 1 := by
  linear_combination hω

/-- From omega^2 + omega + 1 = 0, omega^3 = 1 over any CommRing. -/
theorem omega_cube {R : Type*} [CommRing R] (ω : R) (hω : ω ^ 2 + ω + 1 = 0) :
    ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

/-- Every multiple-of-3 power of omega equals 1. -/
theorem omega_pow_three_mul {R : Type*} [CommRing R] (ω : R) (hω : ω ^ 2 + ω + 1 = 0) (m : ℕ) :
    ω ^ (3 * m) = 1 := by
  rw [pow_mul, omega_cube ω hω, one_pow]

/-- For p = 3*m + 2, omega^(3*m + 2) = omega^2 = -omega - 1. -/
theorem omega_pow_three_mul_add_two {R : Type*} [CommRing R] (ω : R) (hω : ω ^ 2 + ω + 1 = 0)
    (m : ℕ) :
    ω ^ (3 * m + 2) = ω ^ 2 ∧ ω ^ (3 * m + 2) = -ω - 1 := by
  have h1 : ω ^ (3 * m + 2) = ω ^ 2 := by
    rw [pow_add, omega_pow_three_mul ω hω m, one_mul]
  exact ⟨h1, h1.trans (omega_sq ω hω)⟩

/-- For p = 3*m + 2, omega^(2 * (3*m + 2)) = omega. -/
theorem omega_pow_two_mul_three_mul_add_two {R : Type*} [CommRing R] (ω : R)
    (hω : ω ^ 2 + ω + 1 = 0) (m : ℕ) :
    ω ^ (2 * (3 * m + 2)) = ω := by
  have h1 : ω ^ (2 * (3 * m + 2)) = (ω ^ (3 * m + 2)) ^ 2 := by
    rw [mul_comm, pow_mul]
  rw [h1, (omega_pow_three_mul_add_two ω hω m).1]
  linear_combination (ω ^ 2 - ω) * hω

/-- Target theorem ECDLP.R407J0.H2: In any commutative ring R with omega^2 + omega + 1 = 0,
we have omega^3 = 1, omega^(3*m + 2) = omega^2 = -omega - 1, and omega^(2*(3*m + 2)) = omega. -/
theorem H2 {R : Type*} [CommRing R] (ω : R) (hω : ω ^ 2 + ω + 1 = 0) (m : ℕ) :
    ω ^ 3 = 1 ∧
    ω ^ (3 * m + 2) = ω ^ 2 ∧
    ω ^ 2 = -ω - 1 ∧
    ω ^ (2 * (3 * m + 2)) = ω := by
  refine ⟨omega_cube ω hω, (omega_pow_three_mul_add_two ω hω m).1, omega_sq ω hω,
    omega_pow_two_mul_three_mul_add_two ω hω m⟩

/-- Dihedral Frobenius-distortion coordinate relation: for p = 3*m + 2,
pi(psi(x, y)) = ((omega*x)^p, y^p) = (omega^2 * x^p, y^p) = psi^2(pi(x, y)). -/
theorem frobenius_distortion_dihedral_coord {R : Type*} [CommRing R] (ω x y : R)
    (hω : ω ^ 2 + ω + 1 = 0) (m : ℕ) :
    ((ω * x) ^ (3 * m + 2), y ^ (3 * m + 2)) =
      (ω * (ω * x ^ (3 * m + 2)), y ^ (3 * m + 2)) := by
  have hp := (omega_pow_three_mul_add_two ω hω m).1
  rw [mul_pow, hp]
  apply Prod.ext
  · ring
  · rfl

/-- Applying p = 3*m + 2 Frobenius twice fixes omega: omega^((3*m + 2)^2) = omega,
so pi^2 commutes with psi. -/
theorem frobenius_sq_fixes_omega {R : Type*} [CommRing R] (ω : R)
    (hω : ω ^ 2 + ω + 1 = 0) (m : ℕ) :
    ω ^ ((3 * m + 2) * (3 * m + 2)) = ω := by
  have h1 : ω ^ ((3 * m + 2) * (3 * m + 2)) = (ω ^ (3 * m + 2)) ^ (3 * m + 2) := by
    rw [pow_mul]
  rw [h1, (omega_pow_three_mul_add_two ω hω m).1, ← pow_mul]
  exact omega_pow_two_mul_three_mul_add_two ω hω m

/-- Distortion map psi(x, y) = (omega*x, y) preserves y^2 = x^3 + b and has order 3. -/
theorem distortion_preserves_curve {R : Type*} [CommRing R] (ω x y b : R)
    (hω : ω ^ 2 + ω + 1 = 0) (hcurve : y ^ 2 = x ^ 3 + b) :
    y ^ 2 = (ω * x) ^ 3 + b ∧ (ω * (ω * (ω * x)), y) = (x, y) := by
  have h3 := omega_cube ω hω
  constructor
  · rw [mul_pow, h3, one_mul]
    exact hcurve
  · apply Prod.ext
    · linear_combination x * h3
    · rfl

end ECDLP.R407J0
