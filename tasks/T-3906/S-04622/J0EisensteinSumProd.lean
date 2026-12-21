import Mathlib.Tactic

/-!
# Eisenstein Circulant Determinant & Dual `D = -3` Quadratic Norm Identities (D-06/D-05)

Original Lean 4 + Mathlib formalization of the exact symmetric cubic and
quadratic norm identities underlying `ℤ[ω]` (`ω^2 + ω + 1 = 0`, `T-0104`):

1. `eis_circulant_factor`: **exact `3 × 3` circulant determinant factorization**:
   `x^3 + y^3 + z^3 - 3*x*y*z = (x + y + z) * (x + ω*y + ω^2*z) * (x + ω^2*y + ω*z)`!
2. `eis_zero_sum_cube_law`: if `x + y + z = 0`, then **`x^3 + y^3 + z^3 = 3*x*y*z`**
   identically (used in `j = 0` collinearity & Semaev symmetric reduction!).
3. `eis_norm_three_forms`: three equivalent representations of `4 * N(a, b)`:
   `4*(a^2 - a*b + b^2) = (2*a - b)^2 + 3*b^2 = (a + b)^2 + 3*(a - b)^2 = (2*b - a)^2 + 3*a^2`
   (the exact 3-fold `ℤ/3ℤ` symmetry of the hexagonal norm!).
4. `eis_sum_cubes_diff`: `2*(a^2 - a*b + b^2) = a^2 + b^2 + (a - b)^2`
   (exact equilateral triangle squared-edge identity!).
5. `eis_brahmagupta_d3`: exact `D = -3` norm composition:
   `(x^2 + 3*y^2) * (z^2 + 3*w^2) = (x*z - 3*y*w)^2 + 3*(x*w + y*z)^2`!
6. `eis_cubic_disc_norm`: for `u = x + ω*y + ω^2*z` and `v = x + ω^2*y + ω*z`,
   `u * v = x^2 + y^2 + z^2 - x*y - y*z - z*x` identically (Lagrange cubic resolvent!).
-/

namespace J0EisensteinSumProd

/-- **1. Exact `3 × 3` circulant factorization** over any `CommRing R` (`ω^2 + ω + 1 = 0`). -/
theorem eis_circulant_factor {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (x y z : R) :
    x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z =
      (x + y + z) * (x + ω * y + ω ^ 2 * z) * (x + ω ^ 2 * y + ω * z) := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hquad : (x + ω * y + ω ^ 2 * z) * (x + ω ^ 2 * y + ω * z) =
      x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x := by
    calc (x + ω * y + ω ^ 2 * z) * (x + ω ^ 2 * y + ω * z)
        = x ^ 2 + ω ^ 3 * y ^ 2 + ω ^ 3 * z ^ 2 +
            (ω ^ 2 + ω) * (x * y + z * x) + (ω ^ 4 + ω ^ 2) * y * z := by ring
      _ = x ^ 2 + 1 * y ^ 2 + 1 * z ^ 2 +
            (-1) * (x * y + z * x) + (-1) * y * z := by
          rw [hω3,
              show ω ^ 2 + ω = -1 by linear_combination hω,
              show ω ^ 4 + ω ^ 2 = ω * ω ^ 3 + ω ^ 2 by ring, hω3, mul_one,
              show ω + ω ^ 2 = -1 by linear_combination hω]
      _ = x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x := by ring
  rw [mul_assoc (x + y + z), hquad]; ring

/-- **2. Zero-sum cubic law**: `x + y + z = 0 ⇒ x^3 + y^3 + z^3 = 3*x*y*z`. -/
theorem eis_zero_sum_cube_law {R : Type*} [CommRing R] {x y z : R}
    (h0 : x + y + z = 0) :
    x ^ 3 + y ^ 3 + z ^ 3 = 3 * x * y * z := by
  linear_combination (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) * h0

/-- **3. Three-fold hexagonal symmetry of `4 * N(a, b)`**. -/
theorem eis_norm_three_forms {R : Type*} [CommRing R] (a b : R) :
    4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 ∧
    4 * (a ^ 2 - a * b + b ^ 2) = (a + b) ^ 2 + 3 * (a - b) ^ 2 ∧
    4 * (a ^ 2 - a * b + b ^ 2) = (2 * b - a) ^ 2 + 3 * a ^ 2 := by
  exact ⟨by ring, by ring, by ring⟩

/-- **4. Equilateral sum-of-squares identity**: `2*(a^2 - a*b + b^2) = a^2 + b^2 + (a - b)^2`. -/
theorem eis_double_norm_sq {R : Type*} [CommRing R] (a b : R) :
    2 * (a ^ 2 - a * b + b ^ 2) = a ^ 2 + b ^ 2 + (a - b) ^ 2 := by
  ring

/-- **5. Exact `D = -3` norm composition**. -/
theorem eis_brahmagupta_d3 {R : Type*} [CommRing R] (x y z w : R) :
    (x ^ 2 + 3 * y ^ 2) * (z ^ 2 + 3 * w ^ 2) =
      (x * z - 3 * y * w) ^ 2 + 3 * (x * w + y * z) ^ 2 := by
  ring

/-- **6. Exact Lagrange cubic resolvent product**. -/
theorem eis_lagrange_resolvent {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (x y z : R) :
    (x + ω * y + ω ^ 2 * z) * (x + ω ^ 2 * y + ω * z) =
      x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  calc (x + ω * y + ω ^ 2 * z) * (x + ω ^ 2 * y + ω * z)
      = x ^ 2 + ω ^ 3 * y ^ 2 + ω ^ 3 * z ^ 2 +
          (ω ^ 2 + ω) * (x * y + z * x) + (ω * ω ^ 3 + ω ^ 2) * y * z := by ring
    _ = x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x := by
        rw [hω3, show ω ^ 2 + ω = -1 by linear_combination hω, mul_one,
            show ω + ω ^ 2 = -1 by linear_combination hω]; ring

end J0EisensteinSumProd
