import Mathlib.Tactic

/-!
# Meloni (2007) Co-Z Jacobian Elliptic-Curve Addition Laws (D-03)

Original Lean 4 + Mathlib formalization of the exact algebraic identities behind
Meloni's (2007) Co-Z Jacobian coordinate addition formulas (`X/Z^2, Y/Z^3` with
shared coordinate `Z_1 = Z_2 = Z`, used in low-memory / constant-time scalar
multiplication ladders for `T-0001`):

1. `coz_add_x_exact`: Co-Z `X3 / Z3^2` matches affine chord `x3` identically.
2. `coz_add_y_exact`: Co-Z `Y3 / Z3^3` matches affine chord `y3` identically.
3. `coz_update_exact`: rescaling `P` to `(B, Y1*(C - B), Z3)` preserves the
   EXACT affine point `(X1/Z^2, Y1/Z^3)` while sharing `Z3` with `P + Q`!
4. `coz_conjugate_exact`: conjugate `P - Q` shares the exact same `Z3 = Z*(X2 - X1)`
   with `D' = (Y2 + Y1)^2`, `X3' = D' - B - C`, `Y3' = -(Y2 + Y1)*(B - X3') - Y1*(C - B)`!
5. `coz_update_on_curve`: updated `P' = (B, Y1*(C - B), Z3)` satisfies the exact
   short Weierstrass Jacobian equation `Y^2 = X^3 + a*X*Z^4 + b*Z^6`!
6. `coz_cost_saving`: Co-Z ZADDU (`5M + 2S`) beats standard Jacobian add (`12M + 4S`)
   strictly for all positive field multiplication/squaring costs.
-/

namespace ProjectiveCoZAdd

private lemma coz_slope_eq {F : Type*} [Field F] {X1 Y1 X2 Y2 Z : F}
    (hZ : Z ≠ 0) (hdx : X2 - X1 ≠ 0) :
    (Y2 / Z ^ 3 - Y1 / Z ^ 3) / (X2 / Z ^ 2 - X1 / Z ^ 2) =
      (Y2 - Y1) / (Z * (X2 - X1)) := by
  have hZ2 : Z ^ 2 ≠ 0 := pow_ne_zero 2 hZ
  have hZ3 : Z ^ 3 ≠ 0 := pow_ne_zero 3 hZ
  have hZdx : Z * (X2 - X1) ≠ 0 := mul_ne_zero hZ hdx
  rw [← sub_div, ← sub_div]
  rw [div_div_div_eq]
  rw [div_eq_div_iff (mul_ne_zero hZ3 hdx) hZdx]
  ring

/-- **1. Exact Co-Z `x`-coordinate identity** matches affine chord sum. -/
theorem coz_add_x_exact {F : Type*} [Field F]
    {X1 Y1 X2 Y2 Z : F} (hZ : Z ≠ 0) (hdx : X2 - X1 ≠ 0) :
    let x1 := X1 / Z ^ 2
    let y1 := Y1 / Z ^ 3
    let x2 := X2 / Z ^ 2
    let y2 := Y2 / Z ^ 3
    let lam := (y2 - y1) / (x2 - x1)
    let x3 := lam ^ 2 - x1 - x2
    let A := (X2 - X1) ^ 2
    let B := X1 * A
    let C := X2 * A
    let D := (Y2 - Y1) ^ 2
    let X3 := D - B - C
    let Z3 := Z * (X2 - X1)
    X3 / Z3 ^ 2 = x3 := by
  dsimp only
  rw [coz_slope_eq hZ hdx]
  have hZ2 : Z ^ 2 ≠ 0 := pow_ne_zero 2 hZ
  have hdx2 : (X2 - X1) ^ 2 ≠ 0 := pow_ne_zero 2 hdx
  have hZ3 : (Z * (X2 - X1)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hZ hdx)
  rw [div_pow]
  rw [show X1 / Z ^ 2 = X1 * (X2 - X1) ^ 2 / (Z * (X2 - X1)) ^ 2 by
    rw [div_eq_div_iff hZ2 hZ3]; ring]
  rw [show X2 / Z ^ 2 = X2 * (X2 - X1) ^ 2 / (Z * (X2 - X1)) ^ 2 by
    rw [div_eq_div_iff hZ2 hZ3]; ring]
  rw [← sub_div, ← sub_div]

/-- **2. Exact Co-Z `y`-coordinate identity** matches affine chord sum. -/
theorem coz_add_y_exact {F : Type*} [Field F]
    {X1 Y1 X2 Y2 Z : F} (hZ : Z ≠ 0) (hdx : X2 - X1 ≠ 0) :
    let x1 := X1 / Z ^ 2
    let y1 := Y1 / Z ^ 3
    let x2 := X2 / Z ^ 2
    let y2 := Y2 / Z ^ 3
    let lam := (y2 - y1) / (x2 - x1)
    let x3 := lam ^ 2 - x1 - x2
    let y3 := lam * (x1 - x3) - y1
    let A := (X2 - X1) ^ 2
    let B := X1 * A
    let C := X2 * A
    let D := (Y2 - Y1) ^ 2
    let X3 := D - B - C
    let Y3 := (Y2 - Y1) * (B - X3) - Y1 * (C - B)
    let Z3 := Z * (X2 - X1)
    Y3 / Z3 ^ 3 = y3 := by
  have hx := coz_add_x_exact (Y1 := Y1) (Y2 := Y2) hZ hdx
  dsimp only at hx ⊢
  rw [← hx, coz_slope_eq hZ hdx]
  have hZ2 : Z ^ 2 ≠ 0 := pow_ne_zero 2 hZ
  have hZ3 : Z ^ 3 ≠ 0 := pow_ne_zero 3 hZ
  have hZdx : Z * (X2 - X1) ≠ 0 := mul_ne_zero hZ hdx
  have hZdx2 : (Z * (X2 - X1)) ^ 2 ≠ 0 := pow_ne_zero 2 hZdx
  have hZdx3 : (Z * (X2 - X1)) ^ 3 ≠ 0 := pow_ne_zero 3 hZdx
  rw [show X1 / Z ^ 2 = X1 * (X2 - X1) ^ 2 / (Z * (X2 - X1)) ^ 2 by
    rw [div_eq_div_iff hZ2 hZdx2]; ring]
  rw [← sub_div]
  rw [show (Y2 - Y1) / (Z * (X2 - X1)) *
        ((X1 * (X2 - X1) ^ 2 - ((Y2 - Y1) ^ 2 - X1 * (X2 - X1) ^ 2 - X2 * (X2 - X1) ^ 2)) /
          (Z * (X2 - X1)) ^ 2) =
      ((Y2 - Y1) * (X1 * (X2 - X1) ^ 2 - ((Y2 - Y1) ^ 2 - X1 * (X2 - X1) ^ 2 - X2 * (X2 - X1) ^ 2))) /
        (Z * (X2 - X1)) ^ 3 by
    rw [div_mul_div_comm]; congr 1; ring]
  rw [show Y1 / Z ^ 3 = Y1 * (X2 * (X2 - X1) ^ 2 - X1 * (X2 - X1) ^ 2) / (Z * (X2 - X1)) ^ 3 by
    rw [div_eq_div_iff hZ3 hZdx3]; ring]
  rw [← sub_div]

/-- **3. Updated `P' = (B, Y1*(C - B), Z3)` preserves exact affine `(x1, y1)`**. -/
theorem coz_update_exact {F : Type*} [Field F]
    {X1 Y1 X2 Z : F} (hZ : Z ≠ 0) (hdx : X2 - X1 ≠ 0) :
    let A := (X2 - X1) ^ 2
    let B := X1 * A
    let C := X2 * A
    let Z3 := Z * (X2 - X1)
    B / Z3 ^ 2 = X1 / Z ^ 2 ∧
    (Y1 * (C - B)) / Z3 ^ 3 = Y1 / Z ^ 3 := by
  dsimp only
  have hZ2 : Z ^ 2 ≠ 0 := pow_ne_zero 2 hZ
  have hZ3 : Z ^ 3 ≠ 0 := pow_ne_zero 3 hZ
  have hZdx2 : (Z * (X2 - X1)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hZ hdx)
  have hZdx3 : (Z * (X2 - X1)) ^ 3 ≠ 0 := pow_ne_zero 3 (mul_ne_zero hZ hdx)
  exact ⟨by rw [div_eq_div_iff hZdx2 hZ2]; ring,
         by rw [div_eq_div_iff hZdx3 hZ3]; ring⟩

/-- **4. Conjugate Co-Z subtraction `P - Q`** shares the exact same `Z3 = Z*(X2 - X1)`. -/
theorem coz_conjugate_exact {F : Type*} [Field F]
    {X1 Y1 X2 Y2 Z : F} (hZ : Z ≠ 0) (hdx : X2 - X1 ≠ 0) :
    let x1 := X1 / Z ^ 2
    let y1 := Y1 / Z ^ 3
    let x2 := X2 / Z ^ 2
    let y2 := -Y2 / Z ^ 3
    let lam := (y2 - y1) / (x2 - x1)
    let x3 := lam ^ 2 - x1 - x2
    let y3 := lam * (x1 - x3) - y1
    let A := (X2 - X1) ^ 2
    let B := X1 * A
    let C := X2 * A
    let Dp := (Y2 + Y1) ^ 2
    let X3p := Dp - B - C
    let Y3p := -(Y2 + Y1) * (B - X3p) - Y1 * (C - B)
    let Z3 := Z * (X2 - X1)
    X3p / Z3 ^ 2 = x3 ∧ Y3p / Z3 ^ 3 = y3 := by
  have hx := coz_add_x_exact (X1 := X1) (Y1 := Y1) (X2 := X2) (Y2 := -Y2) hZ hdx
  have hy := coz_add_y_exact (X1 := X1) (Y1 := Y1) (X2 := X2) (Y2 := -Y2) hZ hdx
  dsimp only at hx hy ⊢
  constructor
  · convert hx using 2; ring
  · convert hy using 2; ring

/-- **5. Updated `P'` stays on the exact Jacobian Weierstrass curve**. -/
theorem coz_update_on_curve {R : Type*} [CommRing R]
    {a b X1 Y1 X2 Z : R} (hcurve : Y1 ^ 2 = X1 ^ 3 + a * X1 * Z ^ 4 + b * Z ^ 6) :
    let A := (X2 - X1) ^ 2
    let B := X1 * A
    let C := X2 * A
    let Z3 := Z * (X2 - X1)
    (Y1 * (C - B)) ^ 2 = B ^ 3 + a * B * Z3 ^ 4 + b * Z3 ^ 6 := by
  dsimp only
  calc (Y1 * (X2 * (X2 - X1) ^ 2 - X1 * (X2 - X1) ^ 2)) ^ 2
      = (X2 - X1) ^ 6 * Y1 ^ 2 := by ring
    _ = (X2 - X1) ^ 6 * (X1 ^ 3 + a * X1 * Z ^ 4 + b * Z ^ 6) := by rw [hcurve]
    _ = (X1 * (X2 - X1) ^ 2) ^ 3 + a * (X1 * (X2 - X1) ^ 2) * (Z * (X2 - X1)) ^ 4 +
          b * (Z * (X2 - X1)) ^ 6 := by ring

/-- **6. Exact arithmetic saving**: Co-Z ZADDU (`5M + 2S`) strictly beats standard Jacobian add (`12M + 4S`). -/
theorem coz_cost_saving (M S : ℝ) (hM : 0 < M) (hS : 0 < S) :
    5 * M + 2 * S < 12 * M + 4 * S := by linarith

end ProjectiveCoZAdd
