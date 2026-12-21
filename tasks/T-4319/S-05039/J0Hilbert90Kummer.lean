import Mathlib.Tactic

/-!
# Hilbert's Theorem 90 and Skolem-Noether Inner Automorphisms

Formalizes multiplicative Hilbert 90 in quadratic extensions (explicit
sigma-coboundary parametrization of norm-1 elements), additive Hilbert 90
for trace-0 elements, cyclic degree-3 norm-1 coboundaries, and Skolem-Noether
conjugation on 2 x 2 matrices and Hamilton quaternions.
-/

namespace J0Hilbert90Kummer

/-- Quadratic multiplicative Hilbert 90: every norm-1 element a + b sqrt(d)
    (with a != -1) equals (u + v sqrt(d)) / (u - v sqrt(d)) for u = a + 1, v = b. -/
theorem hilbert90_quadratic_explicit {F : Type} [Field F] [CharZero F]
    (d a b : F) (hnorm : a ^ 2 - d * b ^ 2 = 1) (ha : a + 1 ≠ 0) :
    let u := a + 1
    let v := b
    (u ^ 2 + d * v ^ 2) / (u ^ 2 - d * v ^ 2) = a ∧
    (2 * u * v) / (u ^ 2 - d * v ^ 2) = b := by
  dsimp only
  have hden : (a + 1) ^ 2 - d * b ^ 2 = 2 * (a + 1) := by linear_combination hnorm
  have hden_ne : (a + 1) ^ 2 - d * b ^ 2 ≠ 0 := by
    rw [hden]; exact mul_ne_zero (by norm_num) ha
  constructor
  · rw [div_eq_iff hden_ne]
    linear_combination -(a + 1) * hnorm
  · rw [div_eq_iff hden_ne, hden]
    ring

/-- Quadratic additive Hilbert 90: every trace-0 element equals x - sigma(x). -/
theorem hilbert90_additive_quadratic {F : Type} [Field F] [CharZero F] (b : F) :
    let x := b / 2
    let sigma_x := -b / 2
    x + sigma_x = 0 ∧ x - sigma_x = b := by
  dsimp only
  constructor <;> ring

/-- Cyclic degree-3 Hilbert 90: the norm of (x, y, z) / (y, z, x) is identically 1. -/
theorem hilbert90_cubic_norm_one {F : Type} [Field F]
    (x y z : F) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (x / y) * (y / z) * (z / x) = 1 := by
  field_simp [hx, hy, hz]

/-- Skolem-Noether inner automorphism on M_2(R): conjugation by any invertible matrix
    preserves trace and determinant identically. -/
theorem skolem_noether_m2_preserves_invariants {F : Type} [Field F]
    (P Q : Matrix (Fin 2) (Fin 2) F) (hdet : P.det ≠ 0) :
    (P * Q * P⁻¹).det = Q.det ∧
    (P * Q * P⁻¹) 0 0 + (P * Q * P⁻¹) 1 1 = Q 0 0 + Q 1 1 := by
  have hunit : IsUnit P.det := hdet.isUnit
  have hinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hunit
  constructor
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, mul_right_comm,
        Ring.mul_inverse_cancel P.det hunit, one_mul]
  · have htr : Matrix.trace (P * Q * P⁻¹) = Matrix.trace Q := by
      rw [Matrix.trace_mul_cycle, hinv, Matrix.one_mul]
    simpa [Matrix.trace, Fin.sum_univ_two] using htr

/-- Quaternion Skolem-Noether sign flips: conjugation by i, j, k realizes all three
    Klein-4 involutions on the pure imaginary basis (b, c, d). -/
theorem skolem_noether_quaternion_involutions {R : Type} [CommRing R] (b c d : R) :
    let qMul (x y : R × R × R × R) : R × R × R × R :=
      (x.1 * y.1 - x.2.1 * y.2.1 - x.2.2.1 * y.2.2.1 - x.2.2.2 * y.2.2.2,
       x.1 * y.2.1 + x.2.1 * y.1 + x.2.2.1 * y.2.2.2 - x.2.2.2 * y.2.2.1,
       x.1 * y.2.2.1 - x.2.1 * y.2.2.2 + x.2.2.1 * y.1 + x.2.2.2 * y.2.1,
       x.1 * y.2.2.2 + x.2.1 * y.2.2.1 - x.2.2.1 * y.2.1 + x.2.2.2 * y.1)
    let q : R × R × R × R := (0, b, c, d)
    qMul (qMul (0, 1, 0, 0) q) (0, -1, 0, 0) = (0, b, -c, -d) ∧
    qMul (qMul (0, 0, 1, 0) q) (0, 0, -1, 0) = (0, -b, c, -d) ∧
    qMul (qMul (0, 0, 0, 1) q) (0, 0, 0, -1) = (0, -b, -c, d) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> dsimp only <;> ring

end J0Hilbert90Kummer
