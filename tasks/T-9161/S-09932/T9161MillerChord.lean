import Mathlib.Tactic

/-!
# T-9161 (`ECDLP.R393.H1`): Miller Chord-Line Divisor Factorization

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings and fields.

For points `P = (x1, y1)`, `Q = (x2, y2)`, `T = (xT, yT)` on `y^2 = x^3 + a*x + b`,
with chord denominator `d = x2 - x1`, numerator `n = y2 - y1`, cleared sum
abscissa `X3 = n^2 - d^2 * (x1 + x2)`, and cleared Miller chord line
`L_{P,Q}(T) = d * (yT - y1) - n * (xT - x1)`, we prove:
  `L_{P,Q}(T) * L_{-P,-Q}(T) = (xT - x1) * (xT - x2) * (d^2 * xT - X3)`
over any commutative ring `R`, together with antisymmetry, exact vanishing at
`P`, `Q`, and cleared `-(P + Q)`, and the field-level affine divisor &
denominator-elimination identities.
-/

namespace ECDLP.R393

/-- Short Weierstrass curve predicate `y^2 = x^3 + a*x + b`. -/
def onCurve {R : Type*} [CommRing R] (a b x y : R) : Prop :=
  y ^ 2 = x ^ 3 + a * x + b

/-- Chord denominator `d = x2 - x1`. -/
def chordDen {R : Type*} [CommRing R] (x1 x2 : R) : R := x2 - x1

/-- Chord numerator `n = y2 - y1`. -/
def chordNum {R : Type*} [CommRing R] (y1 y2 : R) : R := y2 - y1

/-- Cleared-denominator `x`-coordinate of `P + Q`: `X3 = (y2 - y1)^2 - (x2 - x1)^2 * (x1 + x2)`. -/
def chordX3 {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (y2 - y1) ^ 2 - (x2 - x1) ^ 2 * (x1 + x2)

/-- Cleared-denominator `y`-coordinate of `P + Q`:
`Y3 = (y2 - y1) * ((x2 - x1)^2 * x1 - X3) - (x2 - x1)^3 * y1`. -/
def chordY3 {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (y2 - y1) * ((x2 - x1) ^ 2 * x1 - chordX3 x1 y1 x2 y2) - (x2 - x1) ^ 3 * y1

/-- Cleared-denominator Miller chord line `L_{P,Q}(T) = (x2 - x1)*(yT - y1) - (y2 - y1)*(xT - x1)`. -/
def millerChord {R : Type*} [CommRing R] (x1 y1 x2 y2 xT yT : R) : R :=
  (x2 - x1) * (yT - y1) - (y2 - y1) * (xT - x1)

/-- Field-level affine chord slope `lambda = (y2 - y1) / (x2 - x1)`. -/
def affineSlope {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  (y2 - y1) / (x2 - x1)

/-- Field-level affine sum abscissa `x3 = lambda^2 - x1 - x2`. -/
def affineX3 {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  (affineSlope x1 y1 x2 y2) ^ 2 - x1 - x2

/-- Field-level affine Miller chord line `l_{P,Q}(T) = (yT - y1) - lambda*(xT - x1)`. -/
def affineChord {K : Type*} [Field K] (x1 y1 x2 y2 xT yT : K) : K :=
  (yT - y1) - affineSlope x1 y1 x2 y2 * (xT - x1)

/-- **`ECDLP.R393.H1`**: Over any commutative ring `R`, for points `P = (x1, y1)`,
`Q = (x2, y2)`, and `T = (xT, yT)` on `y^2 = x^3 + a*x + b`, the product of
cleared-denominator Miller chord lines factors as
`L_{P,Q}(T) * L_{-P,-Q}(T) = (xT - x1) * (xT - x2) * (d^2 * xT - X3)`. -/
theorem H1 {R : Type*} [CommRing R] (a b x1 y1 x2 y2 xT yT : R)
    (hP : onCurve a b x1 y1) (hQ : onCurve a b x2 y2) (hT : onCurve a b xT yT) :
    millerChord x1 y1 x2 y2 xT yT * millerChord x1 (-y1) x2 (-y2) xT yT =
      (xT - x1) * (xT - x2) * ((chordDen x1 x2) ^ 2 * xT - chordX3 x1 y1 x2 y2) := by
  simp only [onCurve] at hP hQ hT
  simp only [millerChord, chordDen, chordX3]
  linear_combination
    (x2 - x1) ^ 2 * hT + (x2 - x1) * (xT - x2) * hP - (x2 - x1) * (xT - x1) * hQ

/-- Antisymmetry in `(P, Q)` and invariance of the chord product `L_{P,Q}(T) * L_{-P,-Q}(T)`. -/
theorem H1_swap_symmetry {R : Type*} [CommRing R] (x1 y1 x2 y2 xT yT : R) :
    millerChord x2 y2 x1 y1 xT yT = -millerChord x1 y1 x2 y2 xT yT ∧
    millerChord x2 y2 x1 y1 xT yT * millerChord x2 (-y2) x1 (-y1) xT yT =
      millerChord x1 y1 x2 y2 xT yT * millerChord x1 (-y1) x2 (-y2) xT yT := by
  simp only [millerChord]
  exact ⟨by ring, by ring⟩

/-- Exact vanishing of `L_{P,Q}` at `P`, at `Q`, and (in cleared-denominator form)
at `-(P + Q) = (X3 / d^2, -Y3 / d^3)`. -/
theorem H1_vanishing {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) :
    millerChord x1 y1 x2 y2 x1 y1 = 0 ∧
    millerChord x1 y1 x2 y2 x2 y2 = 0 ∧
    (chordDen x1 x2) * (-chordY3 x1 y1 x2 y2 - (chordDen x1 x2) ^ 3 * y1) -
      (chordNum y1 y2) * (chordX3 x1 y1 x2 y2 - (chordDen x1 x2) ^ 2 * x1) *
        (chordDen x1 x2) = 0 := by
  simp only [millerChord, chordDen, chordNum, chordX3, chordY3]
  exact ⟨by ring, by ring, by ring⟩

/-- Field-level affine divisor factorization: whenever `x2 ≠ x1`,
`l_{P,Q}(T) * l_{-P,-Q}(T) = (xT - x1) * (xT - x2) * (xT - x3)`. -/
theorem H1_field_divisor {K : Type*} [Field K] (a b x1 y1 x2 y2 xT yT : K)
    (hP : onCurve a b x1 y1) (hQ : onCurve a b x2 y2) (hT : onCurve a b xT yT)
    (hd : x2 - x1 ≠ 0) :
    affineChord x1 y1 x2 y2 xT yT * affineChord x1 (-y1) x2 (-y2) xT yT =
      (xT - x1) * (xT - x2) * (xT - affineX3 x1 y1 x2 y2) := by
  have hring := H1 a b x1 y1 x2 y2 xT yT hP hQ hT
  simp only [millerChord, chordDen, chordX3] at hring
  simp only [affineChord, affineX3, affineSlope]
  field_simp [hd]
  linear_combination hring

/-- Miller-step denominator-elimination identity over any field `K`:
`l_{P,Q}(T) / (xT - x3) = (xT - x1) * (xT - x2) / l_{-P,-Q}(T)`. -/
theorem H1_miller_denom_elim {K : Type*} [Field K] (a b x1 y1 x2 y2 xT yT : K)
    (hP : onCurve a b x1 y1) (hQ : onCurve a b x2 y2) (hT : onCurve a b xT yT)
    (hd : x2 - x1 ≠ 0)
    (hv : xT - affineX3 x1 y1 x2 y2 ≠ 0)
    (hl : affineChord x1 (-y1) x2 (-y2) xT yT ≠ 0) :
    affineChord x1 y1 x2 y2 xT yT / (xT - affineX3 x1 y1 x2 y2) =
      (xT - x1) * (xT - x2) / affineChord x1 (-y1) x2 (-y2) xT yT := by
  have hdiv := H1_field_divisor a b x1 y1 x2 y2 xT yT hP hQ hT hd
  rw [div_eq_div_iff hv hl]
  linear_combination hdiv

end ECDLP.R393
