import Mathlib.Tactic

namespace ECDLP.R359

/--
Main theorem `ECDLP.R359.H1`: Brier–Joye $x$-only doubling numerator identity on
any short Weierstrass curve `y^2 = x^3 + a * x + b` over any `CommRing R`.
Proves `(3 * x^2 + a)^2 - 8 * x * y^2 = (x^2 - a)^2 - 8 * b * x`.
-/
theorem H1 {R : Type*} [CommRing R] (a b x y : R)
    (hE : y ^ 2 = x ^ 3 + a * x + b) :
    (3 * x ^ 2 + a) ^ 2 - 8 * x * y ^ 2 = (x ^ 2 - a) ^ 2 - 8 * b * x := by
  linear_combination -8 * x * hE

/--
Field-level affine Brier–Joye $x$-only doubling formula:
over any `Field F` with `char(F) ≠ 2`, for any affine point `(x, y)` on
`y^2 = x^3 + a * x + b` with `y ≠ 0`, the affine doubling $x$-coordinate
`x_dbl = ((3 * x^2 + a) / (2 * y))^2 - 2 * x` equals the purely $x$-only formula
`((x^2 - a)^2 - 8 * b * x) / (4 * (x^3 + a * x + b))`.
-/
theorem brier_joye_affine_field {F : Type*} [Field F] (a b x y : F)
    (h2 : (2 : F) ≠ 0) (hy : y ≠ 0)
    (hE : y ^ 2 = x ^ 3 + a * x + b) :
    let lam : F := (3 * x ^ 2 + a) / (2 * y)
    let x_dbl : F := lam ^ 2 - 2 * x
    4 * (x ^ 3 + a * x + b) ≠ 0 ∧
    x_dbl = ((x ^ 2 - a) ^ 2 - 8 * b * x) / (4 * (x ^ 3 + a * x + b)) := by
  intro lam x_dbl
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have hden : 4 * (x ^ 3 + a * x + b) ≠ 0 := by
    rw [← hE]
    exact mul_ne_zero h4 (pow_ne_zero 2 hy)
  refine ⟨hden, ?_⟩
  dsimp only [x_dbl, lam]
  rw [← hE]
  field_simp [h2, h4, hy]
  rw [hE]
  ring

/--
Inversion-free projective XZ Brier–Joye doubling formula over any `CommRing R`:
for projective coordinates `(X : Z)` with `X = x * Z`, setting
`X2 = (X^2 - a * Z^2)^2 - 8 * b * X * Z^3` and
`Z2 = 4 * Z * (X^3 + a * X * Z^2 + b * Z^3)` satisfies
`X2 = Z^4 * ((x^2 - a)^2 - 8 * b * x)` and
`Z2 = Z^4 * (4 * (x^3 + a * x + b))`,
hence `X2 * (4 * (x^3 + a * x + b)) = Z2 * ((x^2 - a)^2 - 8 * b * x)`.
-/
theorem brier_joye_projective_xz {R : Type*} [CommRing R] (a b x X Z : R)
    (hX : X = x * Z) :
    let X2 : R := (X ^ 2 - a * Z ^ 2) ^ 2 - 8 * b * X * Z ^ 3
    let Z2 : R := 4 * Z * (X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3)
    X2 = Z ^ 4 * ((x ^ 2 - a) ^ 2 - 8 * b * x) ∧
    Z2 = Z ^ 4 * (4 * (x ^ 3 + a * x + b)) ∧
    X2 * (4 * (x ^ 3 + a * x + b)) = Z2 * ((x ^ 2 - a) ^ 2 - 8 * b * x) := by
  subst hX
  exact ⟨by ring, by ring, by ring⟩

/--
Specializations of Brier–Joye doubling to `j = 0` (`a = 0`, e.g. secp256k1)
and `a = -3` (e.g. NIST P-256) over any `CommRing R`.
-/
theorem brier_joye_specializations {R : Type*} [CommRing R] (b x y : R) :
    (y ^ 2 = x ^ 3 + b → (3 * x ^ 2) ^ 2 - 8 * x * y ^ 2 = x * (x ^ 3 - 8 * b)) ∧
    (y ^ 2 = x ^ 3 - 3 * x + b →
      (3 * (x ^ 2 - 1)) ^ 2 - 8 * x * y ^ 2 = (x ^ 2 + 3) ^ 2 - 8 * b * x) := by
  constructor
  · intro h0
    linear_combination -8 * x * h0
  · intro hm3
    linear_combination -8 * x * hm3

end ECDLP.R359
