import Mathlib.Tactic

/-!
# T-8331 companion: Jacobi quartic unified doubling exact curve preservation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R366`
proving `ECDLP.R366.H2`: for the Billet-Joye unified addition formula applied
to `(x,y)+(x,y)`, with `N_x = 2xy`, `D = 1 - d*x^4`, and
`N_y = (y^2 + 2a x^2)(1 + d x^4) + 4 d x^4`, the exact weighted projective
curve equation `N_y^2 = d N_x^4 + 2a N_x^2 D^2 + D^4` holds on
`y^2 = d*x^4 + 2a*x^2 + 1`.
-/

namespace ECDLP.R366

/-- Doubling numerator `N_x = x*y + y*x = 2*x*y`. -/
def dblNx {R : Type*} [CommRing R] (x y : R) : R :=
  x * y + y * x

/-- Doubling denominator `D = 1 - d*x^2*x^2 = 1 - d*x^4`. -/
def dblD {R : Type*} [CommRing R] (d x : R) : R :=
  1 - d * x ^ 2 * x ^ 2

/-- Doubling numerator `N_y` of the Billet-Joye unified formula at `(x,y)` twice. -/
def dblNy {R : Type*} [CommRing R] (d a x y : R) : R :=
  (y * y + 2 * a * x * x) * (1 + d * x ^ 2 * x ^ 2) +
    2 * d * x * x * (x ^ 2 + x ^ 2)

/-- **T-8331 target theorem `ECDLP.R366.H2`**: exact Jacobi quartic curve
preservation for the unified doubling formula. -/
theorem H2 {R : Type*} [CommRing R] (d a x y : R)
    (hcurve : y ^ 2 = d * x ^ 4 + 2 * a * x ^ 2 + 1) :
    dblNy d a x y ^ 2 =
      d * dblNx x y ^ 4 + 2 * a * dblNx x y ^ 2 * dblD d x ^ 2 +
        dblD d x ^ 4 := by
  dsimp only [dblNy, dblNx, dblD]
  linear_combination
    (-2 * a * d ^ 2 * x ^ 10 - 4 * a * d * x ^ 6 - 2 * a * x ^ 2 +
      d ^ 3 * x ^ 12 + d ^ 2 * x ^ 8 * y ^ 2 - 5 * d ^ 2 * x ^ 8 -
      14 * d * x ^ 4 * y ^ 2 - 5 * d * x ^ 4 + y ^ 2 + 1) * hcurve

/-- Affine doubling curve preservation: under nonzero denominator `D`, the
affine doubled point `(N_x/D, N_y/D^2)` lies on the Jacobi quartic. -/
theorem H2_affine {F : Type*} [Field F] (d a x y : F)
    (hcurve : y ^ 2 = d * x ^ 4 + 2 * a * x ^ 2 + 1)
    (hD : dblD d x ≠ 0) :
    (dblNy d a x y / dblD d x ^ 2) ^ 2 =
      d * (dblNx x y / dblD d x) ^ 4 + 2 * a * (dblNx x y / dblD d x) ^ 2 + 1 := by
  have h := H2 d a x y hcurve
  field_simp [hD]
  have hD2 : dblD d x ^ 2 ≠ 0 := pow_ne_zero 2 hD
  field_simp [hD, hD2]
  linear_combination h

end ECDLP.R366
