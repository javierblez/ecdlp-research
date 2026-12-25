import Mathlib.Tactic

/-!
# T-8581 (`ECDLP.R375.H1`): Short Weierstrass Doubling Map and 4-Torsion Identity

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or syntax extensions) in namespace
`ECDLP.R375`.

For the short Weierstrass curve `y^2 = f(x) = x^3 + a*x + b` with
- `f'(x) = 3*x^2 + a`
- `phi2(x) = x^4 - 2*a*x^2 - 8*b*x + a^2`
- `omega2(x) = x^6 + 5*a*x^4 + 20*b*x^3 - 5*a^2*x^2 - 4*a*b*x - 8*b^2 - a^3`

this file proves over any commutative ring `R`:
1. `f'(x)^2 - 8*x*f(x) = phi2(x)`
2. `phi2(x)^3 + a*phi2(x)*(4*f(x))^2 + b*(4*f(x))^3 = omega2(x)^2`
3. `f'(x)*(4*x*f(x) - phi2(x)) - 8*f(x)^2 = omega2(x)`
and over any field `K` (`2 ≠ 0`, `y ≠ 0`, `y^2 = f(x)`):
4. `x(2P) = phi2(x) / (4*f(x))`
5. `y(2P) = omega2(x) / (8*y^3)`
6. `y(2P) = 0 ↔ omega2(x) = 0` (exact 4-torsion characterization for non-2-torsion points).
-/

namespace ECDLP.R375

/-- Cubic curve polynomial `f(x) = x^3 + a*x + b`. -/
def fPoly {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 3 + a * x + b

/-- Formal derivative `f'(x) = 3*x^2 + a`. -/
def fDeriv {R : Type*} [CommRing R] (a x : R) : R :=
  3 * x ^ 2 + a

/-- Doubling numerator polynomial `phi2(x) = x^4 - 2*a*x^2 - 8*b*x + a^2`. -/
def phi2 {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2

/-- 4-torsion polynomial `omega2(x) = psi_4(x, y) / (4*y)`. -/
def omega2 {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 6 + 5 * a * x ^ 4 + 20 * b * x ^ 3 - 5 * a ^ 2 * x ^ 2 -
    4 * a * b * x - 8 * b ^ 2 - a ^ 3

/-- Doubling numerator identity `f'(x)^2 - 8*x*f(x) = phi2(x)` over any `CommRing`. -/
theorem fDeriv_sq_sub_eight_x_f {R : Type*} [CommRing R] (a b x : R) :
    fDeriv a x ^ 2 - 8 * x * fPoly a b x = phi2 a b x := by
  dsimp only [fDeriv, fPoly, phi2]
  ring

/-- Exact 4-torsion curve-preservation identity
`phi2^3 + a*phi2*(4*f)^2 + b*(4*f)^3 = omega2^2` over any `CommRing`. -/
theorem phi2_cubic_eq_omega2_sq {R : Type*} [CommRing R] (a b x : R) :
    phi2 a b x ^ 3 + a * phi2 a b x * (4 * fPoly a b x) ^ 2 +
      b * (4 * fPoly a b x) ^ 3 = omega2 a b x ^ 2 := by
  dsimp only [fPoly, phi2, omega2]
  ring

/-- Cleared-denominator identity for `y(2P)`:
`f'(x)*(4*x*f(x) - phi2(x)) - 8*f(x)^2 = omega2(x)`. -/
theorem y_dbl_numerator_eq_omega2 {R : Type*} [CommRing R] (a b x : R) :
    fDeriv a x * (4 * x * fPoly a b x - phi2 a b x) - 8 * fPoly a b x ^ 2 =
      omega2 a b x := by
  dsimp only [fDeriv, fPoly, phi2, omega2]
  ring

/-- **T-8581 target theorem `ECDLP.R375.H1`**: packaged doubling-numerator and
4-torsion polynomial identities over any commutative ring `R`. -/
theorem H1 {R : Type*} [CommRing R] (a b x : R) :
    fDeriv a x ^ 2 - 8 * x * fPoly a b x = phi2 a b x ∧
    phi2 a b x ^ 3 + a * phi2 a b x * (4 * fPoly a b x) ^ 2 +
      b * (4 * fPoly a b x) ^ 3 = omega2 a b x ^ 2 :=
  ⟨fDeriv_sq_sub_eight_x_f a b x, phi2_cubic_eq_omega2_sq a b x⟩

/-- Over any field `K` (`2 ≠ 0`), for `P = (x, y)` on `y^2 = f(x)` with `y ≠ 0`,
the affine doubling x-coordinate equals `phi2(x) / (4 * f(x))`. -/
theorem doubling_x_eq_phi2_div_4f {K : Type*} [Field K]
    (a b x y : K) (h2 : (2 : K) ≠ 0) (hy0 : y ≠ 0)
    (hcurve : y ^ 2 = fPoly a b x) :
    (fDeriv a x / (2 * y)) ^ 2 - 2 * x = phi2 a b x / (4 * fPoly a b x) := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  rw [← fDeriv_sq_sub_eight_x_f a b x, ← hcurve]
  field_simp [h2, h4, hy0]
  ring

/-- Over any field `K` (`2 ≠ 0`), for `P = (x, y)` on `y^2 = f(x)` with `y ≠ 0`,
the affine doubling y-coordinate equals `omega2(x) / (8 * y^3)`. -/
theorem doubling_y_eq_omega2_div_8y3 {K : Type*} [Field K]
    (a b x y : K) (h2 : (2 : K) ≠ 0) (hy0 : y ≠ 0)
    (hcurve : y ^ 2 = fPoly a b x) :
    (fDeriv a x / (2 * y)) * (x - ((fDeriv a x / (2 * y)) ^ 2 - 2 * x)) - y =
      omega2 a b x / (8 * y ^ 3) := by
  have h8 : (8 : K) ≠ 0 := by
    rw [show (8 : K) = 2 * 2 * 2 by ring]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  rw [← y_dbl_numerator_eq_omega2 a b x, ← fDeriv_sq_sub_eight_x_f a b x, ← hcurve]
  field_simp [h2, h8, hy0]
  ring

/-- Over any field `K` (`2 ≠ 0`), a non-2-torsion point `P = (x, y)` satisfies
`y(2P) = 0` (i.e., `2P` has order 2, so `P` has exact order 4) iff `omega2(x) = 0`. -/
theorem doubling_y_eq_zero_iff_omega2_zero {K : Type*} [Field K]
    (a b x y : K) (h2 : (2 : K) ≠ 0) (hy0 : y ≠ 0)
    (hcurve : y ^ 2 = fPoly a b x) :
    (fDeriv a x / (2 * y)) * (x - ((fDeriv a x / (2 * y)) ^ 2 - 2 * x)) - y = 0 ↔
      omega2 a b x = 0 := by
  rw [doubling_y_eq_omega2_div_8y3 a b x y h2 hy0 hcurve]
  have h8 : (8 : K) ≠ 0 := by
    rw [show (8 : K) = 2 * 2 * 2 by ring]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have h8y3 : 8 * y ^ 3 ≠ 0 := mul_ne_zero h8 (pow_ne_zero 3 hy0)
  exact div_eq_zero_iff.trans (or_iff_left h8y3)

end ECDLP.R375
