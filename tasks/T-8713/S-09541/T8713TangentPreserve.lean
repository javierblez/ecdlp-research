import Mathlib.Tactic

/-!
# T-8713 (`ECDLP.R380.H3`): tangent-line multiplicity-2 factorization and doubling preservation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R380`.
-/

namespace ECDLP.R380

/-- Tangent slope numerator `s = 3x^2 + a`. -/
def tangentS {R : Type*} [CommRing R] (a x : R) : R := 3 * x ^ 2 + a

/-- Tangent slope denominator `d = 2y`. -/
def tangentD {R : Type*} [CommRing R] (y : R) : R := 2 * y

/-- Cleared-denominator tangent doubling x-coordinate `X_2`. -/
def tangentX2 {R : Type*} [CommRing R] (a x y : R) : R :=
  (tangentS a x) ^ 2 - 2 * x * (tangentD y) ^ 2

/-- Cleared-denominator tangent doubling y-coordinate `Y_2`. -/
def tangentY2 {R : Type*} [CommRing R] (a x y : R) : R :=
  y * (tangentD y) ^ 3 +
    tangentS a x * (tangentX2 a x y - x * (tangentD y) ^ 2)

/-- Tangent-line multiplicity-2 factorization identity. -/
theorem tangent_factorization {R : Type*} [CommRing R]
    (a b x y t : R) (h : y ^ 2 = x ^ 3 + a * x + b) :
    (tangentD y) ^ 2 * (t ^ 3 + a * t + b) -
        (y * tangentD y + tangentS a x * (t - x)) ^ 2 =
      (t - x) ^ 2 * ((tangentD y) ^ 2 * t - tangentX2 a x y) := by
  simp only [tangentD, tangentS, tangentX2]
  linear_combination -4 * y ^ 2 * h

/-- Cleared-denominator tangent doubling preserves the general
short-Weierstrass curve `Y_2^2 = X_2^3 + a X_2 d^4 + b d^6`. -/
theorem tangent_curve_preservation {R : Type*} [CommRing R]
    (a b x y : R) (h : y ^ 2 = x ^ 3 + a * x + b) :
    (tangentY2 a x y) ^ 2 =
      (tangentX2 a x y) ^ 3 +
        a * (tangentX2 a x y) * (tangentD y) ^ 4 +
        b * (tangentD y) ^ 6 := by
  simp only [tangentD, tangentS, tangentX2, tangentY2]
  linear_combination 64 * y ^ 6 * h

/-- **T-8713 target theorem `ECDLP.R380.H3`**. -/
theorem H3 {R : Type*} [CommRing R]
    (a b x y t : R) (h : y ^ 2 = x ^ 3 + a * x + b) :
    ((tangentD y) ^ 2 * (t ^ 3 + a * t + b) -
        (y * tangentD y + tangentS a x * (t - x)) ^ 2 =
      (t - x) ^ 2 * ((tangentD y) ^ 2 * t - tangentX2 a x y)) ∧
      (tangentY2 a x y) ^ 2 =
        (tangentX2 a x y) ^ 3 +
          a * (tangentX2 a x y) * (tangentD y) ^ 4 +
          b * (tangentD y) ^ 6 := by
  exact ⟨tangent_factorization a b x y t h,
    tangent_curve_preservation a b x y h⟩

end ECDLP.R380
