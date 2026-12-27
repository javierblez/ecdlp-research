import Mathlib

namespace ECDLP.SemaevS3

/-- The third Semaev summation polynomial for `E_{a,b} : y^2 = x^3 + a x + b`. -/
def S3 {K : Type*} [Field K] (a b x₁ x₂ x₃ : K) : K :=
  (x₁ - x₂) ^ 2 * x₃ ^ 2
    - 2 * ((x₁ + x₂) * (x₁ * x₂ + a) + 2 * b) * x₃
    + (x₁ * x₂ - a) ^ 2 - 4 * b * (x₁ + x₂)

/-- Symmetry under swapping the first two variables. -/
theorem S3_swap₁₂ {K : Type*} [Field K] (a b x₁ x₂ x₃ : K) :
    S3 a b x₁ x₂ x₃ = S3 a b x₂ x₁ x₃ := by
  unfold S3
  ring

/-- Symmetry under swapping the last two variables. -/
theorem S3_swap₂₃ {K : Type*} [Field K] (a b x₁ x₂ x₃ : K) :
    S3 a b x₁ x₂ x₃ = S3 a b x₁ x₃ x₂ := by
  unfold S3
  ring

/-- Chord-addition root soundness: `x(P₁ + P₂)` is a root of `S3(a, b, x₁, x₂, ·)`
when `x₁ ≠ x₂`. -/
theorem S3_chord_addition {K : Type*} [Field K] (a b x₁ y₁ x₂ y₂ : K)
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b)
    (h₂ : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b)
    (hx : x₁ ≠ x₂) :
    S3 a b x₁ x₂ (((y₂ - y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂) = 0 := by
  have hd : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  unfold S3
  field_simp
  linear_combination
    (-(x₁ - x₂) ^ 2 * (a * x₁ + 2 * a * x₂ + 3 * b + x₁ ^ 3 + 2 * x₂ ^ 3
      - y₁ ^ 2 + 4 * y₁ * y₂ - 6 * y₂ ^ 2)) * h₁
    + ((x₁ - x₂) ^ 2 * (4 * a * x₁ - a * x₂ + 3 * b + 4 * x₁ ^ 3 - x₂ ^ 3
      - 4 * y₁ * y₂ + y₂ ^ 2)) * h₂

/-- Doubling root soundness: `x(2P)` is a root of `S3(a, b, x, x, ·)`
when `(2 : K) ≠ 0` and `y ≠ 0`. -/
theorem S3_doubling {K : Type*} [Field K] (a b x y : K)
    (h : y ^ 2 = x ^ 3 + a * x + b)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) :
    S3 a b x x (((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x) = 0 := by
  have h2y : (2 : K) * y ≠ 0 := mul_ne_zero h2 hy
  unfold S3
  field_simp
  linear_combination (16 * y ^ 2 * (3 * x ^ 2 + a) ^ 2) * h

end ECDLP.SemaevS3
