import Mathlib.Tactic

/-!
# T-9162 (`ECDLP.R393.H2`): Miller Tangent-Line Divisor Factorization

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings and fields.

For points `P = (x1, y1)` and `T = (xT, yT)` on `y^2 = x^3 + a*x + b`, with
tangent numerator `m = 3*x1^2 + a`, cleared doubling abscissa
`X_d = (3*x1^2 + a)^2 - 8*x1*y1^2`, cleared Miller tangent line
`L_{P,P}(T) = 2*y1*(yT - y1) - (3*x1^2 + a)*(xT - x1)`, and common-denominator
conjugate tangent line `L_conj(T) = 2*y1*(yT + y1) + (3*x1^2 + a)*(xT - x1)`
(equal to `2*y1 * l_{-P,-P}(T) = -L_{-P,-P}(T)`), we prove over any commutative
ring `R`:
  `L_{P,P}(T) * L_conj(T) = (xT - x1)^2 * (4*y1^2*xT - X_d)`
together with the exact sign relation `L_{-P,-P}(T) = -L_conj(T)`, vanishing at
`P` and cleared `-(2P)`, and the field-level affine divisor factorization
`l_{P,P}(T) * l_{-P,-P}(T) = (xT - x1)^2 * (xT - x(2P))` and denominator
elimination law.
-/

namespace ECDLP.R393

/-- Short Weierstrass curve predicate `y^2 = x^3 + a*x + b`. -/
def onCurveT {R : Type*} [CommRing R] (a b x y : R) : Prop :=
  y ^ 2 = x ^ 3 + a * x + b

/-- Tangent numerator `m = 3*x1^2 + a`. -/
def tangentNum {R : Type*} [CommRing R] (a x1 : R) : R :=
  3 * x1 ^ 2 + a

/-- Cleared-denominator doubling abscissa `X_d = (3*x1^2 + a)^2 - 8*x1*y1^2`. -/
def dblX {R : Type*} [CommRing R] (a x1 y1 : R) : R :=
  (3 * x1 ^ 2 + a) ^ 2 - 8 * x1 * y1 ^ 2

/-- Cleared-denominator doubling ordinate `Y_d = m*(4*x1*y1^2 - X_d) - 8*y1^4`. -/
def dblY {R : Type*} [CommRing R] (a x1 y1 : R) : R :=
  (3 * x1 ^ 2 + a) * (4 * x1 * y1 ^ 2 - dblX a x1 y1) - 8 * y1 ^ 4

/-- Cleared-denominator Miller tangent line at `P`:
`L_{P,P}(T) = 2*y1*(yT - y1) - (3*x1^2 + a)*(xT - x1)`. -/
def millerTangent {R : Type*} [CommRing R] (a x1 y1 xT yT : R) : R :=
  2 * y1 * (yT - y1) - (3 * x1 ^ 2 + a) * (xT - x1)

/-- Common-denominator cleared tangent line at `-P` (`2*y1 * l_{-P,-P}(T)`):
`L_conj(T) = 2*y1*(yT + y1) + (3*x1^2 + a)*(xT - x1)`. -/
def millerTangentConj {R : Type*} [CommRing R] (a x1 y1 xT yT : R) : R :=
  2 * y1 * (yT + y1) + (3 * x1 ^ 2 + a) * (xT - x1)

/-- Field-level affine tangent slope `lambda = (3*x1^2 + a) / (2*y1)`. -/
def affineTangentSlope {K : Type*} [Field K] (a x1 y1 : K) : K :=
  (3 * x1 ^ 2 + a) / (2 * y1)

/-- Field-level doubling abscissa `x(2P) = lambda^2 - 2*x1`. -/
def affineDblX {K : Type*} [Field K] (a x1 y1 : K) : K :=
  (affineTangentSlope a x1 y1) ^ 2 - 2 * x1

/-- Field-level affine Miller tangent line `l_{P,P}(T) = (yT - y1) - lambda*(xT - x1)`. -/
def affineTangent {K : Type*} [Field K] (a x1 y1 xT yT : K) : K :=
  (yT - y1) - affineTangentSlope a x1 y1 * (xT - x1)

/-- **`ECDLP.R393.H2`**: Over any commutative ring `R`, for points `P = (x1, y1)`
and `T = (xT, yT)` on `y^2 = x^3 + a*x + b`:
1. With common denominator `2*y1`, `L_{P,P}(T) * L_conj(T) = (xT - x1)^2 * (4*y1^2*xT - X_d)`;
2. Substituting `y1 -> -y1` directly into `millerTangent` flips the sign of the
   denominator `2*y1`, so `L_{-P,-P}(T) = -L_conj(T)` and
   `L_{P,P}(T) * L_{-P,-P}(T) = -(xT - x1)^2 * (4*y1^2*xT - X_d)`. -/
theorem H2 {R : Type*} [CommRing R] (a b x1 y1 xT yT : R)
    (hP : onCurveT a b x1 y1) (hT : onCurveT a b xT yT) :
    millerTangent a x1 y1 xT yT * millerTangentConj a x1 y1 xT yT =
      (xT - x1) ^ 2 * (4 * y1 ^ 2 * xT - dblX a x1 y1) ∧
    millerTangent a x1 (-y1) xT yT = -millerTangentConj a x1 y1 xT yT ∧
    millerTangent a x1 y1 xT yT * millerTangent a x1 (-y1) xT yT =
      -((xT - x1) ^ 2 * (4 * y1 ^ 2 * xT - dblX a x1 y1)) := by
  simp only [onCurveT] at hP hT
  simp only [millerTangent, millerTangentConj, dblX]
  refine ⟨?_, by ring, ?_⟩
  · linear_combination 4 * y1 ^ 2 * hT - 4 * y1 ^ 2 * hP
  · linear_combination -(4 * y1 ^ 2) * hT + 4 * y1 ^ 2 * hP

/-- Exact vanishing of `L_{P,P}` at `P` and (in cleared-denominator form) at
`-(2P) = (X_d / (4*y1^2), -Y_d / (8*y1^3))`. -/
theorem H2_vanishing {R : Type*} [CommRing R] (a x1 y1 : R) :
    millerTangent a x1 y1 x1 y1 = 0 ∧
    (2 * y1) * (-dblY a x1 y1 - 8 * y1 ^ 4) -
      (3 * x1 ^ 2 + a) * (dblX a x1 y1 - 4 * x1 * y1 ^ 2) * (2 * y1) = 0 := by
  simp only [millerTangent, dblX, dblY]
  exact ⟨by ring, by ring⟩

/-- Field-level affine tangent divisor factorization: whenever `2*y1 ≠ 0`,
`l_{P,P}(T) * l_{-P,-P}(T) = (xT - x1)^2 * (xT - x(2P))` (with `+` sign,
since dividing by `(2*y1)*(-2*y1) = -4*y1^2` cancels the sign). -/
theorem H2_field_divisor {K : Type*} [Field K] (a b x1 y1 xT yT : K)
    (hP : onCurveT a b x1 y1) (hT : onCurveT a b xT yT)
    (h2y : 2 * y1 ≠ 0) :
    affineTangent a x1 y1 xT yT * affineTangent a x1 (-y1) xT yT =
      (xT - x1) ^ 2 * (xT - affineDblX a x1 y1) := by
  have hring := (H2 a b x1 y1 xT yT hP hT).1
  apply mul_right_cancel₀ (pow_ne_zero 2 h2y)
  have h1 : affineTangent a x1 y1 xT yT * (2 * y1) = millerTangent a x1 y1 xT yT := by
    simp only [affineTangent, affineTangentSlope, millerTangent]
    have hm : (3 * x1 ^ 2 + a) / (2 * y1) * (xT - x1) * (2 * y1) =
        (3 * x1 ^ 2 + a) * (xT - x1) := by
      rw [mul_right_comm, div_mul_cancel₀ _ h2y]
    linear_combination -hm
  have h2 : affineTangent a x1 (-y1) xT yT * (2 * y1) = millerTangentConj a x1 y1 xT yT := by
    simp only [affineTangent, affineTangentSlope, millerTangentConj]
    have hdiv : (3 * x1 ^ 2 + a) / (2 * -y1) = -((3 * x1 ^ 2 + a) / (2 * y1)) := by
      rw [show 2 * -y1 = -(2 * y1) by ring, div_neg]
    rw [hdiv]
    have hm : (3 * x1 ^ 2 + a) / (2 * y1) * (xT - x1) * (2 * y1) =
        (3 * x1 ^ 2 + a) * (xT - x1) := by
      rw [mul_right_comm, div_mul_cancel₀ _ h2y]
    linear_combination hm
  have h3 : (xT - affineDblX a x1 y1) * (2 * y1) ^ 2 = 4 * y1 ^ 2 * xT - dblX a x1 y1 := by
    simp only [affineDblX, affineTangentSlope, dblX]
    rw [div_pow]
    have hsq : (3 * x1 ^ 2 + a) ^ 2 / (2 * y1) ^ 2 * (2 * y1) ^ 2 = (3 * x1 ^ 2 + a) ^ 2 :=
      div_mul_cancel₀ _ (pow_ne_zero 2 h2y)
    linear_combination -hsq
  calc
    affineTangent a x1 y1 xT yT * affineTangent a x1 (-y1) xT yT * (2 * y1) ^ 2
        = (affineTangent a x1 y1 xT yT * (2 * y1)) *
            (affineTangent a x1 (-y1) xT yT * (2 * y1)) := by ring
    _ = millerTangent a x1 y1 xT yT * millerTangentConj a x1 y1 xT yT := by rw [h1, h2]
    _ = (xT - x1) ^ 2 * (4 * y1 ^ 2 * xT - dblX a x1 y1) := hring
    _ = (xT - x1) ^ 2 * ((xT - affineDblX a x1 y1) * (2 * y1) ^ 2) := by rw [h3]
    _ = (xT - x1) ^ 2 * (xT - affineDblX a x1 y1) * (2 * y1) ^ 2 := by ring

/-- Miller doubling-step denominator-elimination identity over any field `K`:
`l_{P,P}(T) / (xT - x(2P)) = (xT - x1)^2 / l_{-P,-P}(T)`. -/
theorem H2_miller_denom_elim {K : Type*} [Field K] (a b x1 y1 xT yT : K)
    (hP : onCurveT a b x1 y1) (hT : onCurveT a b xT yT)
    (h2y : 2 * y1 ≠ 0)
    (hv : xT - affineDblX a x1 y1 ≠ 0)
    (hl : affineTangent a x1 (-y1) xT yT ≠ 0) :
    affineTangent a x1 y1 xT yT / (xT - affineDblX a x1 y1) =
      (xT - x1) ^ 2 / affineTangent a x1 (-y1) xT yT := by
  have hdiv := H2_field_divisor a b x1 y1 xT yT hP hT h2y
  rw [div_eq_div_iff hv hl]
  linear_combination hdiv

end ECDLP.R393
