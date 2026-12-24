import Mathlib.Tactic

namespace ECDLP.R359

/--
Main theorem `ECDLP.R359.H2`: Brier–Joye $x$-only differential addition sum and
product identities over any `CommRing R`.
For `(x1, y1)` and `(x2, y2)` on `y^2 = x^3 + a * x + b`, setting
`Nplus = (y2 - y1)^2 - (x1 + x2) * (x2 - x1)^2` and
`Nminus = (y2 + y1)^2 - (x1 + x2) * (x2 - x1)^2`, proves:
1. `Nplus + Nminus = 2 * (x1 + x2) * (x1 * x2 + a) + 4 * b`,
2. `Nplus * Nminus = (x2 - x1)^2 * ((x1 * x2 - a)^2 - 4 * b * (x1 + x2))`.
-/
theorem H2 {R : Type*} [CommRing R] (a b x1 y1 x2 y2 : R)
    (hE1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hE2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b) :
    let Nplus : R := (y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2
    let Nminus : R := (y2 + y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2
    Nplus + Nminus = 2 * (x1 + x2) * (x1 * x2 + a) + 4 * b ∧
    Nplus * Nminus = (x2 - x1) ^ 2 * ((x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2)) := by
  intro Nplus Nminus
  constructor
  · dsimp only [Nplus, Nminus]
    linear_combination 2 * hE1 + 2 * hE2
  · have hsym : Nplus * Nminus =
        (y2 ^ 2 + y1 ^ 2 - (x1 + x2) * (x2 - x1) ^ 2) ^ 2 - 4 * y1 ^ 2 * y2 ^ 2 := by
      dsimp only [Nplus, Nminus]
      ring
    rw [hsym, hE1, hE2]
    ring

/--
Field-level affine differential addition identities:
over any `Field F`, for distinct-`x` points `(x1, y1)` and `(x2, y2)` (`x2 ≠ x1`) on
`y^2 = x^3 + a * x + b`, the affine sum and difference $x$-coordinates
`x_plus = ((y2 - y1) / (x2 - x1))^2 - x1 - x2` and
`x_minus = ((y2 + y1) / (x2 - x1))^2 - x1 - x2` satisfy:
1. `x_plus + x_minus = (2 * (x1 + x2) * (x1 * x2 + a) + 4 * b) / (x2 - x1)^2`,
2. `x_plus * x_minus = ((x1 * x2 - a)^2 - 4 * b * (x1 + x2)) / (x2 - x1)^2`.
-/
theorem brier_joye_diff_add_field {F : Type*} [Field F] (a b x1 y1 x2 y2 : F)
    (hx : x2 - x1 ≠ 0)
    (hE1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hE2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b) :
    let x_plus : F := ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2
    let x_minus : F := ((y2 + y1) / (x2 - x1)) ^ 2 - x1 - x2
    x_plus + x_minus = (2 * (x1 + x2) * (x1 * x2 + a) + 4 * b) / (x2 - x1) ^ 2 ∧
    x_plus * x_minus = ((x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2)) / (x2 - x1) ^ 2 := by
  intro x_plus x_minus
  have h2 := H2 a b x1 y1 x2 y2 hE1 hE2
  have hxp : x_plus = ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2) / (x2 - x1) ^ 2 := by
    dsimp only [x_plus]
    field_simp [hx]
    ring
  have hxm : x_minus = ((y2 + y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2) / (x2 - x1) ^ 2 := by
    dsimp only [x_minus]
    field_simp [hx]
    ring
  constructor
  · rw [hxp, hxm, ← add_div, h2.1]
  · rw [hxp, hxm, div_mul_div_comm, h2.2]
    have hsq : (x2 - x1) ^ 2 ≠ 0 := pow_ne_zero 2 hx
    rw [mul_div_mul_left _ _ hsq]

/--
Inversion-free projective XZ Brier–Joye differential addition (sum form and product form)
over any `CommRing R`:
for `X1 = x1 * Z1`, `X2 = x2 * Z2`, `X0 = xm * Z0`:
- Sum form (`X3_sum, Z3_sum`) satisfies
  `X3_sum * (x2 - x1)^2 = Z3_sum * ((2*(x1 + x2)*(x1*x2 + a) + 4*b) - xm*(x2 - x1)^2)`
  (works even when `xm = 0`);
- Product form (`X3_prod, Z3_prod`) satisfies
  `X3_prod * (xm * (x2 - x1)^2) = Z3_prod * ((x1*x2 - a)^2 - 4*b*(x1 + x2))`.
-/
theorem brier_joye_projective_diff_add {R : Type*} [CommRing R]
    (a b x1 x2 xm X1 Z1 X2 Z2 X0 Z0 : R)
    (h1 : X1 = x1 * Z1) (h2 : X2 = x2 * Z2) (h0 : X0 = xm * Z0) :
    let D : R := (X2 * Z1 - X1 * Z2) ^ 2
    let X3_sum : R :=
      Z0 * (2 * (X1 * Z2 + X2 * Z1) * (X1 * X2 + a * Z1 * Z2) + 4 * b * Z1 ^ 2 * Z2 ^ 2) -
        X0 * D
    let Z3_sum : R := Z0 * D
    let X3_prod : R :=
      Z0 * ((X1 * X2 - a * Z1 * Z2) ^ 2 - 4 * b * Z1 * Z2 * (X1 * Z2 + X2 * Z1))
    let Z3_prod : R := X0 * D
    X3_sum * (x2 - x1) ^ 2 =
      Z3_sum * (2 * (x1 + x2) * (x1 * x2 + a) + 4 * b - xm * (x2 - x1) ^ 2) ∧
    X3_prod * (xm * (x2 - x1) ^ 2) =
      Z3_prod * ((x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2)) := by
  subst h1 h2 h0
  exact ⟨by ring, by ring⟩

end ECDLP.R359
