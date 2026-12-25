import Mathlib.Tactic

/-!
# T-9194 (`ECDLP.R418J0.H3`): KSS18 `j = 0` GLV eigenvalue and short basis

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.
-/

namespace ECDLP.R418J0

/-- KSS18 subgroup order polynomial `r(w) = 343 w^6 + 37 w^3 + 1`. -/
def kssR {R : Type*} [CommRing R] (w : R) : R :=
  343 * w ^ 6 + 37 * w ^ 3 + 1

/-- KSS18 GLV eigenvalue `lambda(w) = 343 w^3 + 18`. -/
def glvLambda {R : Type*} [CommRing R] (w : R) : R :=
  343 * w ^ 3 + 18

/-- Short-basis first vector `(19 w^3 + 1, w^3)`. -/
def glvV1 {R : Type*} [CommRing R] (w : R) : R × R :=
  (19 * w ^ 3 + 1, w ^ 3)

/-- Short-basis second vector `(-w^3, 18 w^3 + 1)`. -/
def glvV2 {R : Type*} [CommRing R] (w : R) : R × R :=
  (-(w ^ 3), 18 * w ^ 3 + 1)

/-- Determinant of two 2D vectors `(a,b)` and `(c,d)`: `a*d - b*c`. -/
def glvDet {R : Type*} [CommRing R] (u v : R × R) : R :=
  u.1 * v.2 - u.2 * v.1

/-- `Z[omega]`-norm form `a^2 + a*b + b^2`. -/
def glvNorm {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 2 + a * b + b ^ 2

/-- **`ECDLP.R418J0.H3`**: over any commutative ring and for all `w`:
1. `lambda^2 + lambda + 1 = 343 r(w)`;
2. `(19 w^3 + 1) + w^3 lambda = r(w)`;
3. `(-w^3) + (18 w^3 + 1) lambda = 18 r(w)`;
4. `det(v1, v2) = r(w)`;
5. `(18 w^3 + 1)^2 + (18 w^3 + 1) w^3 + (w^3)^2 = r(w)`. -/
theorem H3 {R : Type*} [CommRing R] :
    ∀ w : R,
      glvLambda w ^ 2 + glvLambda w + 1 = 343 * kssR w ∧
      (19 * w ^ 3 + 1) + w ^ 3 * glvLambda w = kssR w ∧
      (-(w ^ 3)) + (18 * w ^ 3 + 1) * glvLambda w = 18 * kssR w ∧
      glvDet (glvV1 w) (glvV2 w) = kssR w ∧
      glvNorm (18 * w ^ 3 + 1) (w ^ 3) = kssR w := by
  intro w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [glvLambda, kssR]
    ring
  · simp only [glvLambda, kssR]
    ring
  · simp only [glvLambda, kssR]
    ring
  · simp only [glvDet, glvV1, glvV2, kssR]
    ring
  · simp only [glvNorm, kssR]
    ring

end ECDLP.R418J0
