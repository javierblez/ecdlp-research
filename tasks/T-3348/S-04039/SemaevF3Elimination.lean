import Mathlib.Tactic

/-!
# Semaev's Third Summation Polynomial `f_3` Symmetry, Exactness, and Discriminant (D-10)

Original Lean 4 + Mathlib formalization of Semaev's 3rd summation polynomial
`f_3(x_1, x_2, x_3)` for `E : y^2 = x^3 + a*x + b` over any `CommRing R`, the
algebraic core of index-calculus / Weil-descent attacks on ECDLP:

1. `f3_symm_12`: `f3 a b x1 x2 x3 = f3 a b x2 x1 x3`.
2. `f3_symm_23`: `f3 a b x1 x2 x3 = f3 a b x1 x3 x2` (giving full `S_3` symmetry).
3. `f3_vanishes_on_sum`: for any two curve points `(x1, y1), (x2, y2)` with `x1 ≠ x2`
   (over an `IsDomain R`) and sum abscissa `x3` satisfying
   `(x2 - x1)^2 * (x3 + x1 + x2) = (y2 - y1)^2`, `f3 a b x1 x2 x3 = 0`.
4. `f3_vanishes_on_diff`: symmetric identity for `P_1 - P_2` with
   `(x2 - x1)^2 * (x3 + x1 + x2) = (y2 + y1)^2`.
5. `f3_diag_doubles`: on the diagonal `x1 = x2`, `f3 a b x1 x1 x3 = 0` iff
   `4 * (x1^3 + a * x1 + b) * x3 = x1^4 - 2 * a * x1^2 - 8 * b * x1 + a^2`
   (the exact elliptic curve doubling abscissa formula!).
6. `f3_disc_x3`: the discriminant of `f_3(x_1, x_2, x_3)` viewed as a quadratic in
   `x_3` factors identically as `16 * (x1^3 + a*x1 + b) * (x2^3 + a*x2 + b)`!
-/

namespace SemaevF3Elimination

/-- Semaev's third summation polynomial for `y^2 = x^3 + a*x + b`. -/
def f3 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 -
    2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3 +
    (x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2)

/-- **1. Transposition symmetry in `(x1, x2)`**. -/
theorem f3_symm_12 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) :
    f3 a b x1 x2 x3 = f3 a b x2 x1 x3 := by
  unfold f3; ring

/-- **2. Transposition symmetry in `(x2, x3)`** (together with `f3_symm_12`, full `S_3`). -/
theorem f3_symm_23 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) :
    f3 a b x1 x2 x3 = f3 a b x1 x3 x2 := by
  unfold f3; ring

/-- **3. Exact vanishing on `x(P_1 + P_2)`** over any integral domain with `x1 ≠ x2`. -/
theorem f3_vanishes_on_sum {R : Type*} [CommRing R] [IsDomain R]
    {a b x1 y1 x2 y2 x3 : R}
    (hne : x1 ≠ x2)
    (hc1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hc2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hx3 : (x2 - x1) ^ 2 * (x3 + x1 + x2) = (y2 - y1) ^ 2) :
    f3 a b x1 x2 x3 = 0 := by
  have h1 : (x1 - x2) ^ 2 * x3 = (y2 - y1) ^ 2 - (x1 - x2) ^ 2 * (x1 + x2) := by
    linear_combination hx3
  have h2 : (x1 - x2) ^ 2 * x3 - ((x1 + x2) * (x1 * x2 + a) + 2 * b) = -2 * y1 * y2 := by
    linear_combination h1 + hc1 + hc2
  have h3 : ((x1 - x2) ^ 2 * x3 - ((x1 + x2) * (x1 * x2 + a) + 2 * b)) ^ 2 =
      4 * y1 ^ 2 * y2 ^ 2 := by
    rw [h2]; ring
  have h4 : (x1 - x2) ^ 2 * f3 a b x1 x2 x3 = 0 := by
    unfold f3
    linear_combination h3 + 4 * y2 ^ 2 * hc1 + 4 * (x1 ^ 3 + a * x1 + b) * hc2
  have hsq_ne : (x1 - x2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne)
  exact (mul_eq_zero.mp h4).resolve_left hsq_ne

/-- **4. Exact vanishing on `x(P_1 - P_2)`** over any integral domain with `x1 ≠ x2`. -/
theorem f3_vanishes_on_diff {R : Type*} [CommRing R] [IsDomain R]
    {a b x1 y1 x2 y2 x3 : R}
    (hne : x1 ≠ x2)
    (hc1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hc2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hx3 : (x2 - x1) ^ 2 * (x3 + x1 + x2) = (y2 + y1) ^ 2) :
    f3 a b x1 x2 x3 = 0 := by
  have hy3 : (x2 - x1) ^ 2 * (x3 + x1 + x2) = (y2 - (-y1)) ^ 2 := by simpa using hx3
  have hc1' : (-y1) ^ 2 = x1 ^ 3 + a * x1 + b := by simpa using hc1
  exact f3_vanishes_on_sum hne hc1' hc2 hy3

/-- **5. Diagonal specialization equals the curve doubling relation**. -/
theorem f3_diag_doubles {R : Type*} [CommRing R] (a b x1 x3 : R) :
    f3 a b x1 x1 x3 =
      (x1 ^ 4 - 2 * a * x1 ^ 2 - 8 * b * x1 + a ^ 2) -
        4 * (x1 ^ 3 + a * x1 + b) * x3 := by
  unfold f3; ring

/-- **6. Discriminant of `f_3` in `x_3` factors into the two curve RHS values**. -/
theorem f3_disc_x3 {R : Type*} [CommRing R] (a b x1 x2 : R) :
    (2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b)) ^ 2 -
        4 * (x1 - x2) ^ 2 * ((x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2)) =
      16 * (x1 ^ 3 + a * x1 + b) * (x2 ^ 3 + a * x2 + b) := by
  ring

end SemaevF3Elimination
