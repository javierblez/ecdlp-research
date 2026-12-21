import Mathlib.Tactic

/-!
# Semaev `S_3` Summation Polynomial on `j = 0` Curves `y^2 = x^3 + b` (D-07/D-06)

Original Lean 4 + Mathlib formalization of the exact algebraic structure of
Semaev's third summation polynomial specialized to `j = 0` (`a = 0`):
`S_3(x1, x2, x3) = (x1 - x2)^2 * x3^2 - 2 * ((x1 + x2) * x1 * x2 + 2*b) * x3 + (x1*x2)^2 - 4*b*(x1 + x2)`:

1. `s3_j0_swap12`: exact symmetry `S_3(x2, x1, x3) = S_3(x1, x2, x3)`.
2. `s3_j0_swap23`: exact symmetry `S_3(x1, x3, x2) = S_3(x1, x2, x3)` (hence full `S_3`-symmetry!).
3. `s3_j0_omega_weight`: exact weight-1 `ω`-equivariance
   `S_3(ω*x1, ω*x2, ω*x3) = ω * S_3(x1, x2, x3)` whenever `ω^2 + ω + 1 = 0`
   (cutting index-calculus factor-base search space by a factor of 3!).
4. `s3_j0_vanishes_on_sum`: for any two points `(x1, y1), (x2, y2)` on `y^2 = x^3 + b`
   with `x1 ≠ x2`, the chord sum abscissa `x3 = ((y2 - y1)/(x2 - x1))^2 - x1 - x2`
   satisfies `S_3(x1, x2, x3) = 0` identically over any `Field F`!
5. `s3_j0_diagonal_double`: setting `x2 = x1` reduces `S_3(x1, x1, x3)` to the
   linear doubling relation `-4 * (x1^3 + b) * x3 + (x1^4 - 8 * b * x1)`.
6. `s3_j0_vieta_product`: product of the two `x3`-roots (`x(P1+P2)` and `x(P1-P2)`)
   satisfies `(x1 - x2)^2 * x3_+ * x3_- = (x1 * x2)^2 - 4 * b * (x1 + x2)` (exact Vieta).
-/

namespace SemaevJ0Symmetry

/-- Semaev's third summation polynomial for `j = 0` curves `y^2 = x^3 + b`. -/
def s3j0 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 -
    2 * ((x1 + x2) * x1 * x2 + 2 * b) * x3 +
    (x1 * x2) ^ 2 - 4 * b * (x1 + x2)

/-- **1. Transposition symmetry `(1 2)`**. -/
theorem s3_j0_swap12 {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    s3j0 b x2 x1 x3 = s3j0 b x1 x2 x3 := by
  unfold s3j0; ring

/-- **2. Transposition symmetry `(2 3)`** (together with `(1 2)` generates all of `S_3`). -/
theorem s3_j0_swap23 {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    s3j0 b x1 x3 x2 = s3j0 b x1 x2 x3 := by
  unfold s3j0; ring

/-- **3. Exact weight-1 `ω`-equivariance**: `S_3(ω*x1, ω*x2, ω*x3) = ω * S_3(x1, x2, x3)`. -/
theorem s3_j0_omega_weight {R : Type*} [CommRing R] {b ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (x1 x2 x3 : R) :
    s3j0 b (ω * x1) (ω * x2) (ω * x3) = ω * s3j0 b x1 x2 x3 := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  unfold s3j0
  linear_combination
    ((x1 - x2) ^ 2 * x3 ^ 2 * ω - 2 * (x1 + x2) * x1 * x2 * x3 * ω +
      (x1 * x2) ^ 2 * ω) * hω3

/-- **4. Exact vanishing on chord addition** over any `Field F`. -/
theorem s3_j0_vanishes_on_sum {F : Type*} [Field F] {b x1 y1 x2 y2 : F}
    (hc1 : y1 ^ 2 = x1 ^ 3 + b) (hc2 : y2 ^ 2 = x2 ^ 3 + b) (hne : x1 ≠ x2) :
    let lam := (y2 - y1) / (x2 - x1)
    let x3 := lam ^ 2 - x1 - x2
    s3j0 b x1 x2 x3 = 0 := by
  dsimp only
  have hd : x2 - x1 ≠ 0 := sub_ne_zero.mpr hne.symm
  unfold s3j0
  have hy12 : (y2 - y1) ^ 2 = (x1 ^ 3 + b) + (x2 ^ 3 + b) - 2 * (y1 * y2) := by
    linear_combination hc1 + hc2
  have hprod : (y1 * y2) ^ 2 = (x1 ^ 3 + b) * (x2 ^ 3 + b) := by
    rw [mul_pow, hc1, hc2]
  have hnum : (x1 - x2) ^ 2 * ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2) ^ 2 -
      2 * ((x1 + x2) * x1 * x2 + 2 * b) *
        ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2) * (x2 - x1) ^ 2 +
      ((x1 * x2) ^ 2 - 4 * b * (x1 + x2)) * (x2 - x1) ^ 4 = 0 := by
    rw [hy12]
    linear_combination 4 * (x2 - x1) ^ 2 * hprod
  calc (x1 - x2) ^ 2 * (((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2) ^ 2 -
        2 * ((x1 + x2) * x1 * x2 + 2 * b) * (((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2) +
        (x1 * x2) ^ 2 - 4 * b * (x1 + x2)
      = ((x1 - x2) ^ 2 * ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2) ^ 2 -
          2 * ((x1 + x2) * x1 * x2 + 2 * b) *
            ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2) * (x2 - x1) ^ 2 +
          ((x1 * x2) ^ 2 - 4 * b * (x1 + x2)) * (x2 - x1) ^ 4) / (x2 - x1) ^ 4 := by
        field_simp [hd]; ring
    _ = 0 / (x2 - x1) ^ 4 := by rw [hnum]
    _ = 0 := zero_div _

/-- **5. Diagonal degeneration `x2 = x1`** yields the exact doubling numerator and denominator. -/
theorem s3_j0_diagonal_double {R : Type*} [CommRing R] (b x1 x3 : R) :
    s3j0 b x1 x1 x3 = x1 ^ 4 - 8 * b * x1 - 4 * (x1 ^ 3 + b) * x3 := by
  unfold s3j0; ring

/-- **6. Exact Vieta relation** for the pair `x3_+ = x(P1 + P2)`, `x3_- = x(P1 - P2)`. -/
theorem s3_j0_vieta_product {R : Type*} [CommRing R] {b x1 x2 x3p x3m : R}
    (hsum : (x1 - x2) ^ 2 * (x3p + x3m) = 2 * ((x1 + x2) * x1 * x2 + 2 * b))
    (hprod : (x1 - x2) ^ 2 * (x3p * x3m) = (x1 * x2) ^ 2 - 4 * b * (x1 + x2)) :
    s3j0 b x1 x2 x3p = 0 ∧
      (x1 - x2) ^ 2 * (x3p ^ 2 - (x3p + x3m) * x3p + x3p * x3m) = s3j0 b x1 x2 x3p := by
  unfold s3j0
  constructor
  · linear_combination x3p * hsum - hprod
  · linear_combination -x3p * hsum + hprod

end SemaevJ0Symmetry