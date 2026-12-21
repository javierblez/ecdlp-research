import Mathlib.Tactic

/-!
# Lutz-Nagell Theorem Algebraic Core: Discriminant Divisibility & 2- and 3-Torsion (D-05/D-07)

Original Lean 4 + Mathlib formalization of the exact polynomial identities behind
the Lutz-Nagell theorem (1935/1937) for integral torsion points `(x, y)` on
short Weierstrass elliptic curves `E : y^2 = x^3 + a*x + b` (`a, b ∈ ℤ`, `T-0001`):

1. `ln_silverman_identity`: exact Silverman VIII.7.1 polynomial identity:
   `(3*x^2 + 4*a) * φ_2(x) - (3*x^3 - 5*a*x - 27*b) * f(x) = 4*a^3 + 27*b^2`,
   where `f(x) = x^3 + a*x + b` and `φ_2(x) = x^4 - 2*a*x^2 - 8*b*x + a^2`!
2. `ln_duplication_phi2`: exact relation `(f'(x))^2 - 8*x*f(x) = φ_2(x)` proving
   `x([2]P) = φ_2(x) / (4*y^2)` whenever `y^2 = f(x)` (`y ≠ 0`)!
3. `ln_y_sq_dvd_disc`: **Lutz-Nagell divisibility theorem**: for ANY integers
   `a, b, x, y, x2` with `y^2 = x^3 + a*x + b` and `4*y^2*x2 = φ_2(x)`,
   `y^2 ∣ (4*a^3 + 27*b^2)` (and hence `y^2 ∣ Δ = -16*(4*a^3 + 27*b^2)`)!
4. `ln_two_torsion_criterion`: `[2]P = O` (`y = 0`) implies `x ∣ b` for every
   integral 2-torsion point `(x, 0)` on `y^2 = x^3 + a*x + b`!
5. `ln_bezout_resultant`: exact Bézout identity between `f(x)` and `f'(x)`:
   `(6*a*x^2 - 9*b*x + 4*a^2)*(3*x^2 + a) + (-18*a*x + 27*b)*(x^3 + a*x + b) = 4*a^3 + 27*b^2`,
   proving `f` and `f'` are coprime whenever `Δ ≠ 0` (smoothness criterion!).
6. `ln_three_torsion_psi3`: the 3-torsion division polynomial
   `ψ_3(x) = 3*x^4 + 6*a*x^2 + 12*b*x - a^2` satisfies
   `ψ_3(x) = 2*f'(x)*f(x) - 0`? Wait: exact identity
   `ψ_3(x) = 3*x*φ_2(x) + ...` → specifically
   `ψ_3(x) = 4*f(x)*f''(x) - (f'(x))^2` — Wait: `f''(x) = 6*x`, let's verify:
   `12*x*(x^3 + a*x + b) - (3*x^2 + a)^2 = 3*x^4 + 6*a*x^2 + 12*b*x - a^2 = ψ_3(x)`!
-/

namespace LutzNagellTorsion

def fCurve {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 3 + a * x + b

def fDeriv {R : Type*} [CommRing R] (a x : R) : R :=
  3 * x ^ 2 + a

def phi2 {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2

def psi3 {R : Type*} [CommRing R] (a b x : R) : R :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

/-- **1. Exact Silverman VIII.7.1 identity** linking `φ_2`, `f`, and `4a^3 + 27b^2`. -/
theorem ln_silverman_identity {R : Type*} [CommRing R] (a b x : R) :
    (3 * x ^ 2 + 4 * a) * phi2 a b x - (3 * x ^ 3 - 5 * a * x - 27 * b) * fCurve a b x =
      4 * a ^ 3 + 27 * b ^ 2 := by
  unfold phi2 fCurve; ring

/-- **2. Duplication numerator identity**: `(f'(x))^2 - 8*x*f(x) = φ_2(x)`
(giving `x([2]P) = φ_2(x) / (4*y^2)` on `y^2 = f(x)`). -/
theorem ln_duplication_phi2 {R : Type*} [CommRing R] (a b x : R) :
    (fDeriv a x) ^ 2 - 8 * x * fCurve a b x = phi2 a b x := by
  unfold fDeriv fCurve phi2; ring

/-- **3. Lutz-Nagell `y^2 ∣ (4*a^3 + 27*b^2)` divisibility theorem** over `ℤ`. -/
theorem ln_y_sq_dvd_disc {a b x y x2 : ℤ}
    (hcurve : y ^ 2 = fCurve a b x) (hdbl : 4 * y ^ 2 * x2 = phi2 a b x) :
    y ^ 2 ∣ (4 * a ^ 3 + 27 * b ^ 2) := by
  have hid := ln_silverman_identity a b x
  rw [← hcurve, ← hdbl] at hid
  refine ⟨(3 * x ^ 2 + 4 * a) * (4 * x2) - (3 * x ^ 3 - 5 * a * x - 27 * b), ?_⟩
  linarith

/-- **4. Integral 2-torsion divisibility**: `y = 0` forces `x ∣ b`. -/
theorem ln_two_torsion_criterion {a b x : ℤ} (h0 : fCurve a b x = 0) :
    x ∣ b := by
  unfold fCurve at h0
  exact ⟨-(x ^ 2 + a), by linarith⟩

/-- **5. Smoothness Bézout resultant identity** between `f(x)` and `f'(x)`. -/
theorem ln_bezout_resultant {R : Type*} [CommRing R] (a b x : R) :
    (6 * a * x ^ 2 - 9 * b * x + 4 * a ^ 2) * fDeriv a x +
      (-18 * a * x + 27 * b) * fCurve a b x = 4 * a ^ 3 + 27 * b ^ 2 := by
  unfold fDeriv fCurve; ring

/-- **6. Exact 3-torsion division polynomial identity**:
`ψ_3(x) = 12*x*f(x) - (f'(x))^2` (vanishing iff the tangent line at `P` is an inflection!). -/
theorem ln_three_torsion_psi3 {R : Type*} [CommRing R] (a b x : R) :
    psi3 a b x = 12 * x * fCurve a b x - (fDeriv a x) ^ 2 := by
  unfold psi3 fCurve fDeriv; ring

end LutzNagellTorsion
