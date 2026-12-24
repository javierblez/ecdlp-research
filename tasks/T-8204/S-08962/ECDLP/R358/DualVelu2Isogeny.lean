import Mathlib.Tactic

namespace ECDLP.R358

/--
Main theorem `ECDLP.R358.H2`: Dual Vélu $2$-isogeny numerator and doubling $x$-coordinate
identity on $E_{A, B} : y^2 = x^3 + A x^2 + B x$ over any `CommRing R`.
Given `y^2 = x^3 + A * x^2 + B * x`, both:
1. the cleared numerator of `x(φ̂(φ(x, y)))`, namely
   `(x^2 + A * x + B)^2 - 2 * A * x * (x^2 + A * x + B) + (A^2 - 4 * B) * x^2`, and
2. the cleared-denominator doubling $x$-coordinate
   `(3 * x^2 + 2 * A * x + B)^2 - 4 * (A + 2 * x) * y^2`,
equal `(x^2 - B)^2` identically.
-/
theorem H2 {R : Type*} [CommRing R] (A B x y : R)
    (hE : y ^ 2 = x ^ 3 + A * x ^ 2 + B * x) :
    ((x ^ 2 + A * x + B) ^ 2 - 2 * A * x * (x ^ 2 + A * x + B) +
      (A ^ 2 - 4 * B) * x ^ 2 = (x ^ 2 - B) ^ 2) ∧
    ((3 * x ^ 2 + 2 * A * x + B) ^ 2 - 4 * (A + 2 * x) * y ^ 2 = (x ^ 2 - B) ^ 2) := by
  constructor
  · ring
  · linear_combination -4 * (A + 2 * x) * hE

/--
Cleared-denominator curve preservation of the forward Vélu $2$-isogeny
`φ(x, y) = ((x^2 + A * x + B) / x, y * (x^2 - B) / x^2)` from
`E_{A, B} : y^2 = x^3 + A * x^2 + B * x` to `E' : Y^2 = X^3 - 2 * A * X^2 + (A^2 - 4 * B) * X`.
-/
theorem phi_2isogeny_curve_cleared {R : Type*} [CommRing R] (A B x y : R)
    (hE : y ^ 2 = x ^ 3 + A * x ^ 2 + B * x) :
    (y * (x ^ 2 - B)) ^ 2 =
      x * ((x ^ 2 + A * x + B) ^ 3 - 2 * A * x * (x ^ 2 + A * x + B) ^ 2 +
           (A ^ 2 - 4 * B) * x ^ 2 * (x ^ 2 + A * x + B)) := by
  linear_combination (x ^ 2 - B) ^ 2 * hE

/--
Exact Field-level dual $2$-isogeny composition `φ̂(φ(x, y)) = [2](x, y)` in BOTH `x` and `y`
coordinates over any field `F` of characteristic `≠ 2`.
For any affine point `(x, y)` on `E_{A, B}` with `x ≠ 0` and `y ≠ 0`:
- `φ(x, y) = (X, Y) = ((x^2 + A * x + B) / x, y * (x^2 - B) / x^2)` lies on `E_{-2A, A^2 - 4B}`;
- `φ̂(X, Y) = ((X^2 - 2*A*X + A^2 - 4*B) / (4*X), Y * (X^2 - (A^2 - 4*B)) / (8*X^2))`
  equals `[2](x, y) = (λ^2 - A - 2*x, λ*(x - x_dbl) - y)` where `λ = (3*x^2 + 2*A*x + B)/(2*y)`.
-/
theorem dual_2isogeny_comp_eq_double {F : Type*} [Field F] (A B x y : F)
    (h2 : (2 : F) ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hE : y ^ 2 = x ^ 3 + A * x ^ 2 + B * x) :
    let X : F := (x ^ 2 + A * x + B) / x
    let Y : F := y * (x ^ 2 - B) / x ^ 2
    let x_hat : F := (X ^ 2 - 2 * A * X + (A ^ 2 - 4 * B)) / (4 * X)
    let y_hat : F := Y * (X ^ 2 - (A ^ 2 - 4 * B)) / (8 * X ^ 2)
    let lam : F := (3 * x ^ 2 + 2 * A * x + B) / (2 * y)
    let x_dbl : F := lam ^ 2 - A - 2 * x
    let y_dbl : F := lam * (x - x_dbl) - y
    Y ^ 2 = X ^ 3 - 2 * A * X ^ 2 + (A ^ 2 - 4 * B) * X ∧
    x_hat = (x ^ 2 - B) ^ 2 / (4 * y ^ 2) ∧
    x_hat = x_dbl ∧
    y_hat = y_dbl := by
  intro X Y x_hat y_hat lam x_dbl y_dbl
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have h8 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 * 4 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h4
  have hX_eq : X = y ^ 2 / x ^ 2 := by
    dsimp only [X]
    field_simp [hx]
    linear_combination -hE
  have hX_ne : X ≠ 0 := by
    rw [hX_eq]
    exact div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
  have hon' : Y ^ 2 = X ^ 3 - 2 * A * X ^ 2 + (A ^ 2 - 4 * B) * X := by
    dsimp only [X, Y]
    field_simp [hx]
    rw [hE]
    ring
  have hx_closed : x_hat = (x ^ 2 - B) ^ 2 / (4 * y ^ 2) := by
    dsimp only [x_hat]
    have h4X : (4 : F) * X ≠ 0 := mul_ne_zero h4 hX_ne
    have h4y2 : (4 : F) * y ^ 2 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 2 hy)
    rw [div_eq_div_iff h4X h4y2]
    dsimp only [X]
    field_simp [hx]
    rw [hE]
    ring
  have hx_dbl_closed : x_dbl = (x ^ 2 - B) ^ 2 / (4 * y ^ 2) := by
    dsimp only [x_dbl, lam]
    field_simp [h2, h4, hy]
    rw [hE]
    ring
  have hx_eq : x_hat = x_dbl := hx_closed.trans hx_dbl_closed.symm
  have hy_eq : y_hat = y_dbl := by
    dsimp only [y_hat, y_dbl, x_dbl, lam]
    rw [hX_eq]
    dsimp only [Y]
    field_simp [h2, h4, h8, hx, hy]
    have hy4 : y ^ 4 = (y ^ 2) ^ 2 := by ring
    rw [hy4, hE]
    ring
  exact ⟨hon', hx_closed, hx_eq, hy_eq⟩

/--
Reverse dual composition `φ(φ̂(X, Y)) = [2](X, Y)` on the codomain curve
`E' : Y^2 = X^3 - 2 * A * X^2 + (A^2 - 4 * B) * X` over any field `F` of characteristic `≠ 2`.
-/
theorem reverse_2isogeny_comp_eq_double {F : Type*} [Field F] (A B X Y : F)
    (h2 : (2 : F) ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0)
    (hE' : Y ^ 2 = X ^ 3 - 2 * A * X ^ 2 + (A ^ 2 - 4 * B) * X) :
    let x1 : F := (X ^ 2 - 2 * A * X + (A ^ 2 - 4 * B)) / (4 * X)
    let y1 : F := Y * (X ^ 2 - (A ^ 2 - 4 * B)) / (8 * X ^ 2)
    let X_comp : F := (x1 ^ 2 + A * x1 + B) / x1
    let Y_comp : F := y1 * (x1 ^ 2 - B) / x1 ^ 2
    let lam' : F := (3 * X ^ 2 - 4 * A * X + (A ^ 2 - 4 * B)) / (2 * Y)
    let X_dbl : F := lam' ^ 2 + 2 * A - 2 * X
    let Y_dbl : F := lam' * (X - X_dbl) - Y
    X_comp = X_dbl ∧ Y_comp = Y_dbl := by
  intro x1 y1 X_comp Y_comp lam' X_dbl Y_dbl
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have h8 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 * 4 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h4
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 4 * 4 := by norm_num
    rw [this]
    exact mul_ne_zero h4 h4
  have hx1_eq : x1 = Y ^ 2 / (4 * X ^ 2) := by
    dsimp only [x1]
    field_simp [h4, hX]
    linear_combination -hE'
  constructor
  · dsimp only [X_comp, X_dbl, lam']
    rw [hx1_eq]
    field_simp [h2, h4, h16, hX, hY]
    rw [hE']
    ring
  · dsimp only [Y_comp, Y_dbl, X_dbl, lam']
    rw [hx1_eq]
    dsimp only [y1]
    field_simp [h2, h4, h8, h16, hX, hY]
    have hY4 : Y ^ 4 = (Y ^ 2) ^ 2 := by ring
    rw [hY4, hE']
    ring

end ECDLP.R358
