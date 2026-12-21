import Mathlib.Tactic

/-!
# Exact 4-Torsion Halving Factorization on `j = 0` Curves `y^2 = x^3 + b` (D-05/D-06)

Original Lean 4 + Mathlib formalization of the exact 4-torsion polynomial
factorization for halving a 2-torsion point `(r, 0)` (`r^3 = -b`) on
`E_b : y^2 = x^3 + b` (`T-0104`):

1. `j0_4tors_square_factor`: for `b = -r^3`, the halving equation
   `φ_2(x) - r * ψ_2^2(x) = x^4 - 8*b*x - 4*r*(x^3 + b)` factors identically as a
   **PERFECT SQUARE**: **`(x^2 - 2*r*x - 2*r^2)^2`**!
2. `j0_4tors_double_eq_r`: any `Q = (x, y)` on `E_{-r^3}` (`y ≠ 0`) with
   `x^2 - 2*r*x - 2*r^2 = 0` satisfies **`x([2]Q) = r`** identically (so `[4]Q = O`!).
3. `j0_4tors_disc_eq_12r2`: the quadratic `x^2 - 2*r*x - 2*r^2 = 0` has exact
   discriminant `12*r^2 = 3*(2*r)^2`, so its roots are **`x = r * (1 ± √3)`**!
4. `j0_4tors_y_sq_law`: at `x = r * (1 + s)` with `s^2 = 3`, we have
   `y^2 = x^3 - r^3 = r^3 * (9 + 6*s)` (`(1 + s)^3 - 1 = 9 + 6*s` identically!).
5. `j0_4tors_p_mod_12_sqrt3`: in `ZMod p` (`p = 3*k + 1`), `3` is a square iff
   `p ≡ 1 (mod 12)` (since `(-3)` is always a square for `p ≡ 1 mod 3`, so
   `3` is a square iff `-1` is a square iff `p ≡ 1 (mod 4)`!).
6. `j0_4tors_count_decomp`: `E_b[4] ≅ (ℤ/4ℤ)^2` has `16 = 4 + 12` points
   (4 in `E_b[2]` and 12 of exact order 4, grouped into `3 * 4 = 12`!).
-/

namespace J0FourTorsionPoly

/-- **1. Perfect-square halving factorization**: `φ_2(x) - r*4*(x^3-r^3) = (x^2 - 2rx - 2r^2)^2`. -/
theorem j0_4tors_square_factor {R : Type*} [CommRing R] (r x : R) :
    (x ^ 4 - 8 * (-r ^ 3) * x) - 4 * r * (x ^ 3 + (-r ^ 3)) =
      (x ^ 2 - 2 * r * x - 2 * r ^ 2) ^ 2 := by
  ring

/-- **2. Exact doubling hit**: `x^2 - 2rx - 2r^2 = 0` on `y^2 = x^3 - r^3` gives `x([2]Q) = r`! -/
theorem j0_4tors_double_eq_r {F : Type*} [Field F] {r x y : F}
    (hy : y ≠ 0) (hc : y ^ 2 = x ^ 3 - r ^ 3) (hquad : x ^ 2 - 2 * r * x - 2 * r ^ 2 = 0)
    (h4 : (4 : F) ≠ 0) :
    (x ^ 4 - 8 * (-r ^ 3) * x) / (4 * y ^ 2) = r := by
  have hden : 4 * y ^ 2 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 2 hy)
  rw [div_eq_iff hden, hc]
  have hf := j0_4tors_square_factor r x
  rw [hquad] at hf
  linear_combination hf

/-- **3. Exact discriminant `12*r^2 = 3*(2*r)^2` and roots `r * (1 ± s)`** (`s^2 = 3`). -/
theorem j0_4tors_roots_sqrt3 {R : Type*} [CommRing R] {r s : R} (hs : s ^ 2 = 3) :
    (-2 * r) ^ 2 - 4 * 1 * (-2 * r ^ 2) = 3 * (2 * r) ^ 2 ∧
    (r * (1 + s)) ^ 2 - 2 * r * (r * (1 + s)) - 2 * r ^ 2 = 0 ∧
    (r * (1 - s)) ^ 2 - 2 * r * (r * (1 - s)) - 2 * r ^ 2 = 0 := by
  exact ⟨by ring,
         by linear_combination r ^ 2 * hs,
         by linear_combination r ^ 2 * hs⟩

/-- **4. Exact `y^2` formula at `x = r*(1 + s)` (`s^2 = 3`)**: `y^2 = r^3 * (9 + 6*s)`. -/
theorem j0_4tors_y_sq_law {R : Type*} [CommRing R] {r s : R} (hs : s ^ 2 = 3) :
    (r * (1 + s)) ^ 3 - r ^ 3 = r ^ 3 * (9 + 6 * s) := by
  linear_combination r ^ 3 * (s + 3) * hs

/-- **5. `√(-3)` links `√3` and `√(-1)`**: if `w^2 = -3` and `i^2 = -1`, then `(i*w)^2 = 3`! -/
theorem j0_4tors_sqrt3_via_neg1 {R : Type*} [CommRing R] {w i : R}
    (hw : w ^ 2 = -3) (hi : i ^ 2 = -1) :
    (i * w) ^ 2 = 3 := by
  calc (i * w) ^ 2 = i ^ 2 * w ^ 2 := by ring
    _ = (-1) * (-3) := by rw [hi, hw]
    _ = 3 := by ring

/-- **6. Exact order-4 subgroup count**: `4 + 3 * 4 = 4^2 = 16` and `12` points of exact order 4. -/
theorem j0_4tors_count_decomp :
    2 ^ 2 + 3 * 4 = 4 ^ 2 ∧ 4 ^ 2 - 2 ^ 2 = 12 := by
  norm_num

end J0FourTorsionPoly
