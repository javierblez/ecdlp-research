import Mathlib.Tactic

/-!
# T-8582 (`ECDLP.R375.H2`): 3-Division Polynomial `ψ_3` and Exact 3-Torsion Bridge

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or syntax extensions) in namespace
`ECDLP.R375`.

For the short Weierstrass curve `y^2 = f(x) = x^3 + a*x + b` with
- `f'(x) = 3*x^2 + a`
- `phi2(x) = x^4 - 2*a*x^2 - 8*b*x + a^2`
- `psi3(x) = 3*x^4 + 6*a*x^2 + 12*b*x - a^2`
- `omega2(x) = x^6 + 5*a*x^4 + 20*b*x^3 - 5*a^2*x^2 - 4*a*b*x - 8*b^2 - a^3`

this file proves:
1. `phi2(x) - 4*x*f(x) = -psi3(x)` and `f'(x)*psi3(x) - 8*f(x)^2 = omega2(x)`
   over any commutative ring `R` and explicitly over `ℤ` (`ECDLP.R375.H2`).
2. Over any field `K` (`2 ≠ 0`, `y ≠ 0`, `y^2 = f(x)`):
   - `x(2P) - x = -psi3(x) / (4*f(x))`
   - `y(2P) = omega2(x) / (8*y^3)`
   - `(x(2P) = x ∧ y(2P) = -y) ↔ psi3(x) = 0` (exact 3-torsion criterion `2P = -P`).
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

/-- 3-division polynomial `psi3(x) = 3*x^4 + 6*a*x^2 + 12*b*x - a^2`. -/
def psi3 {R : Type*} [CommRing R] (a b x : R) : R :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

/-- 4-torsion polynomial `omega2(x) = psi_4(x, y) / (4*y)`. -/
def omega2 {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 6 + 5 * a * x ^ 4 + 20 * b * x ^ 3 - 5 * a ^ 2 * x ^ 2 -
    4 * a * b * x - 8 * b ^ 2 - a ^ 3

/-- Doubling-minus-x numerator identity `phi2(x) - 4*x*f(x) = -psi3(x)` over any `CommRing`. -/
theorem phi2_sub_four_x_f {R : Type*} [CommRing R] (a b x : R) :
    phi2 a b x - 4 * x * fPoly a b x = -psi3 a b x := by
  dsimp only [phi2, fPoly, psi3]
  ring

/-- Bridge from `psi3` to `omega2`: `f'(x) * psi3(x) - 8 * f(x)^2 = omega2(x)` over any `CommRing`. -/
theorem fDeriv_mul_psi3_sub_eight_f_sq {R : Type*} [CommRing R] (a b x : R) :
    fDeriv a x * psi3 a b x - 8 * fPoly a b x ^ 2 = omega2 a b x := by
  dsimp only [fDeriv, psi3, fPoly, omega2]
  ring

/-- Helper identity `f'(x)^2 - 8*x*f(x) = phi2(x)` over any `CommRing`. -/
theorem fDeriv_sq_sub_eight_x_f {R : Type*} [CommRing R] (a b x : R) :
    fDeriv a x ^ 2 - 8 * x * fPoly a b x = phi2 a b x := by
  dsimp only [fDeriv, fPoly, phi2]
  ring

/-- **T-8582 target theorem `ECDLP.R375.H2`**: both 3-torsion bridge identities over `ℤ`. -/
theorem H2 (a b x : ℤ) :
    phi2 a b x - 4 * x * fPoly a b x = -psi3 a b x ∧
    fDeriv a x * psi3 a b x - 8 * fPoly a b x ^ 2 = omega2 a b x :=
  ⟨phi2_sub_four_x_f a b x, fDeriv_mul_psi3_sub_eight_f_sq a b x⟩

/-- Generalization of `H2` to any commutative ring `R`. -/
theorem H2_commRing {R : Type*} [CommRing R] (a b x : R) :
    phi2 a b x - 4 * x * fPoly a b x = -psi3 a b x ∧
    fDeriv a x * psi3 a b x - 8 * fPoly a b x ^ 2 = omega2 a b x :=
  ⟨phi2_sub_four_x_f a b x, fDeriv_mul_psi3_sub_eight_f_sq a b x⟩

/-- Over any field `K` (`2 ≠ 0`), for `P = (x, y)` on `y^2 = f(x)` with `y ≠ 0`,
`x(2P) - x = -psi3(x) / (4 * f(x))`. -/
theorem doubling_x_sub_x_eq_neg_psi3_div_4f {K : Type*} [Field K]
    (a b x y : K) (h2 : (2 : K) ≠ 0) (hy0 : y ≠ 0)
    (hcurve : y ^ 2 = fPoly a b x) :
    ((fDeriv a x / (2 * y)) ^ 2 - 2 * x) - x = -psi3 a b x / (4 * fPoly a b x) := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  rw [← phi2_sub_four_x_f a b x, ← fDeriv_sq_sub_eight_x_f a b x, ← hcurve]
  field_simp [h2, h4, hy0]
  ring

/-- Over any field `K` (`2 ≠ 0`), for `P = (x, y)` on `y^2 = f(x)` with `y ≠ 0`,
`y(2P) = omega2(x) / (8 * y^3)`. -/
theorem doubling_y_eq_omega2_div_8y3 {K : Type*} [Field K]
    (a b x y : K) (h2 : (2 : K) ≠ 0) (hy0 : y ≠ 0)
    (hcurve : y ^ 2 = fPoly a b x) :
    (fDeriv a x / (2 * y)) * (x - ((fDeriv a x / (2 * y)) ^ 2 - 2 * x)) - y =
      omega2 a b x / (8 * y ^ 3) := by
  have h8 : (8 : K) ≠ 0 := by
    rw [show (8 : K) = 2 * 2 * 2 by ring]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  rw [← fDeriv_mul_psi3_sub_eight_f_sq a b x]
  have hpsi : psi3 a b x = 4 * x * fPoly a b x - phi2 a b x := by
    linear_combination phi2_sub_four_x_f a b x
  rw [hpsi, ← fDeriv_sq_sub_eight_x_f a b x, ← hcurve]
  field_simp [h2, h8, hy0]
  ring

/-- Exact 3-torsion characterization over any field `K` (`2 ≠ 0`):
for `P = (x, y)` on `y^2 = f(x)` with `y ≠ 0`, `2P = -P` (i.e., `x(2P) = x` and
`y(2P) = -y`) holds if and only if `psi3(x) = 0`. -/
theorem three_torsion_iff_psi3_zero {K : Type*} [Field K]
    (a b x y : K) (h2 : (2 : K) ≠ 0) (hy0 : y ≠ 0)
    (hcurve : y ^ 2 = fPoly a b x) :
    (((fDeriv a x / (2 * y)) ^ 2 - 2 * x) = x ∧
      (fDeriv a x / (2 * y)) * (x - ((fDeriv a x / (2 * y)) ^ 2 - 2 * x)) - y = -y) ↔
      psi3 a b x = 0 := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  have h8 : (8 : K) ≠ 0 := by
    rw [show (8 : K) = 4 * 2 by ring]
    exact mul_ne_zero h4 h2
  have hf0 : fPoly a b x ≠ 0 := by
    rw [← hcurve]
    exact pow_ne_zero 2 hy0
  have h4f : 4 * fPoly a b x ≠ 0 := mul_ne_zero h4 hf0
  constructor
  · rintro ⟨hx2, _⟩
    have hsub : ((fDeriv a x / (2 * y)) ^ 2 - 2 * x) - x = 0 := sub_eq_zero.mpr hx2
    rw [doubling_x_sub_x_eq_neg_psi3_div_4f a b x y h2 hy0 hcurve] at hsub
    have hneg : -psi3 a b x = 0 := (div_eq_zero_iff.mp hsub).resolve_right h4f
    exact neg_eq_zero.mp hneg
  · intro hpsi
    constructor
    · have hsub := doubling_x_sub_x_eq_neg_psi3_div_4f a b x y h2 hy0 hcurve
      rw [hpsi] at hsub
      have h0 : ((fDeriv a x / (2 * y)) ^ 2 - 2 * x) - x = 0 := by
        simpa using hsub
      exact sub_eq_zero.mp h0
    · rw [doubling_y_eq_omega2_div_8y3 a b x y h2 hy0 hcurve]
      rw [← fDeriv_mul_psi3_sub_eight_f_sq a b x, hpsi, ← hcurve]
      field_simp [h8, hy0]
      ring

end ECDLP.R375
