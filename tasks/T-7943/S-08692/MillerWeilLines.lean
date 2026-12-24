import Mathlib

namespace ECDLP.MillerWeilLines

/-- Miller line function `ℓ(xQ, yQ) = yQ - y1 - lam * (xQ - x1)` passing through `(x1, y1)`
    with slope `lam`. -/
def millerLine {R : Type*} [CommRing R] (x1 y1 lam xQ yQ : R) : R :=
  yQ - y1 - lam * (xQ - x1)

/-- Vertical line function `v(xQ) = xQ - xR` through `(xR, ±yR)`. -/
def millerVert {R : Type*} [CommRing R] (xR xQ : R) : R :=
  xQ - xR

/-! ### Part 1: Tangent Line Cubic Factorization & `Q ↦ -Q` Norm Identity -/

/-- Exact tangent-line cubic factorization over any `CommRing`:
    if `y1^2 = x1^3 + a*x1 + b`, `2*y1*lam = 3*x1^2 + a`, and `x3 = lam^2 - 2*x1`, then
    `(x^3 + a*x + b) - (y1 + lam*(x - x1))^2 = (x - x1)^2 * (x - x3)`. -/
theorem miller_tangent_cubic_factor {R : Type*} [CommRing R]
    {a b x1 y1 lam x3 : R}
    (hon1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (htan : 2 * y1 * lam = 3 * x1 ^ 2 + a)
    (hx3 : x3 = lam ^ 2 - 2 * x1) (x : R) :
    (x ^ 3 + a * x + b) - (y1 + lam * (x - x1)) ^ 2 =
      (x - x1) ^ 2 * (x - x3) := by
  linear_combination -hon1 - (x - x1) * htan + (x - x1) ^ 2 * hx3

/-- Tangent-line `Q ↦ -Q` norm identity over any `CommRing`:
    for `P = (x1, y1)` and `Q = (xQ, yQ)` on `y^2 = x^3 + a*x + b` with `-Q = (xQ, -yQ)`,
    `ℓ_{P,P}(Q) * ℓ_{P,P}(-Q) = -(xQ - x1)^2 * (xQ - x_{[2]P})`. -/
theorem miller_tangent_neg_norm {R : Type*} [CommRing R]
    {a b x1 y1 lam x3 xQ yQ : R}
    (hon1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (honQ : yQ ^ 2 = xQ ^ 3 + a * xQ + b)
    (htan : 2 * y1 * lam = 3 * x1 ^ 2 + a)
    (hx3 : x3 = lam ^ 2 - 2 * x1) :
    millerLine x1 y1 lam xQ yQ * millerLine x1 y1 lam xQ (-yQ) =
      -((xQ - x1) ^ 2 * (xQ - x3)) := by
  have hfac := miller_tangent_cubic_factor hon1 htan hx3 xQ
  simp only [millerLine]
  linear_combination -honQ - hfac

/-- Field form of `miller_tangent_cubic_factor` with explicit slope `lam = (3*x1^2 + a)/(2*y1)`. -/
theorem miller_tangent_cubic_factor_field {K : Type*} [Field K]
    {a b x1 y1 : K}
    (hon1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b) (hy : 2 * y1 ≠ 0) (x : K) :
    let lam := (3 * x1 ^ 2 + a) / (2 * y1)
    let x3 := lam ^ 2 - 2 * x1
    (x ^ 3 + a * x + b) - (y1 + lam * (x - x1)) ^ 2 =
      (x - x1) ^ 2 * (x - x3) := by
  dsimp only
  have htan : 2 * y1 * ((3 * x1 ^ 2 + a) / (2 * y1)) = 3 * x1 ^ 2 + a :=
    mul_div_cancel₀ _ hy
  exact miller_tangent_cubic_factor hon1 htan rfl x

/-- Field form of `miller_tangent_neg_norm` with explicit slope `lam = (3*x1^2 + a)/(2*y1)`. -/
theorem miller_tangent_neg_norm_field {K : Type*} [Field K]
    {a b x1 y1 xQ yQ : K}
    (hon1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (honQ : yQ ^ 2 = xQ ^ 3 + a * xQ + b)
    (hy : 2 * y1 ≠ 0) :
    let lam := (3 * x1 ^ 2 + a) / (2 * y1)
    let x3 := lam ^ 2 - 2 * x1
    millerLine x1 y1 lam xQ yQ * millerLine x1 y1 lam xQ (-yQ) =
      -((xQ - x1) ^ 2 * (xQ - x3)) := by
  dsimp only
  have htan : 2 * y1 * ((3 * x1 ^ 2 + a) / (2 * y1)) = 3 * x1 ^ 2 + a :=
    mul_div_cancel₀ _ hy
  exact miller_tangent_neg_norm hon1 honQ htan rfl

/-! ### Part 2: Chord Line Cubic Factorization & `Q ↦ -Q` Norm Identity -/

/-- Exact chord-line cubic factorization over any `CommRing` (cleared of `x2 - x1` denominators):
    for `P1 = (x1, y1)` and `P2 = (x2, y2)` on `y^2 = x^3 + a*x + b` with
    `(x2 - x1) * lam = y2 - y1` and `x3 = lam^2 - x1 - x2`,
    `(x2 - x1) * ((x^3 + a*x + b) - (y1 + lam*(x - x1))^2)
      = (x2 - x1) * (x - x1) * (x - x2) * (x - x3)`. -/
theorem miller_chord_cubic_factor {R : Type*} [CommRing R]
    {a b x1 y1 x2 y2 lam x3 : R}
    (hon1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hon2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hchord : (x2 - x1) * lam = y2 - y1)
    (hx3 : x3 = lam ^ 2 - x1 - x2) (x : R) :
    (x2 - x1) * ((x ^ 3 + a * x + b) - (y1 + lam * (x - x1)) ^ 2) =
      (x2 - x1) * (x - x1) * (x - x2) * (x - x3) := by
  linear_combination
    (x - x2) * hon1
    - (x - x1) * hon2
    - (x - x1) * (y2 + y1 + (x2 - x1) * lam) * hchord
    + (x - x1) * (x2 - x1) * (x - x2) * hx3

/-- Chord-line `Q ↦ -Q` norm identity over any `CommRing` (for arbitrary `P1, P2` with
    `(x2 - x1) * lam = y2 - y1`, `x3 = lam^2 - x1 - x2`):
    `(x2 - x1) * ℓ_{P1,P2}(Q) * ℓ_{P1,P2}(-Q)
      = -(x2 - x1) * (xQ - x1) * (xQ - x2) * (xQ - x3)`. -/
theorem miller_chord_neg_norm {R : Type*} [CommRing R]
    {a b x1 y1 x2 y2 lam x3 xQ yQ : R}
    (hon1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hon2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (honQ : yQ ^ 2 = xQ ^ 3 + a * xQ + b)
    (hchord : (x2 - x1) * lam = y2 - y1)
    (hx3 : x3 = lam ^ 2 - x1 - x2) :
    (x2 - x1) * millerLine x1 y1 lam xQ yQ * millerLine x1 y1 lam xQ (-yQ) =
      -((x2 - x1) * (xQ - x1) * (xQ - x2) * (xQ - x3)) := by
  have hfac := miller_chord_cubic_factor hon1 hon2 hchord hx3 xQ
  simp only [millerLine]
  linear_combination -(x2 - x1) * honQ - hfac

/-- Field form of `miller_chord_cubic_factor` for distinct `x1 ≠ x2` with
    explicit slope `lam = (y2 - y1) / (x2 - x1)`. -/
theorem miller_chord_cubic_factor_field {K : Type*} [Field K]
    {a b x1 y1 x2 y2 : K}
    (hon1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hon2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hne : x2 - x1 ≠ 0) (x : K) :
    let lam := (y2 - y1) / (x2 - x1)
    let x3 := lam ^ 2 - x1 - x2
    (x ^ 3 + a * x + b) - (y1 + lam * (x - x1)) ^ 2 =
      (x - x1) * (x - x2) * (x - x3) := by
  dsimp only
  have hchord : (x2 - x1) * ((y2 - y1) / (x2 - x1)) = y2 - y1 :=
    mul_div_cancel₀ _ hne
  have hmul := miller_chord_cubic_factor hon1 hon2 hchord rfl x
  have hmul' : (x2 - x1) * ((x ^ 3 + a * x + b) - (y1 + (y2 - y1) / (x2 - x1) * (x - x1)) ^ 2) =
      (x2 - x1) * ((x - x1) * (x - x2) * (x - (((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2))) := by
    linear_combination hmul
  exact mul_left_cancel₀ hne hmul'

/-- Field form of `miller_chord_neg_norm` for distinct `x1 ≠ x2`, cancelling `(x2 - x1)`:
    `ℓ_{P1,P2}(Q) * ℓ_{P1,P2}(-Q) = -(xQ - x1) * (xQ - x2) * (xQ - x_{P1+P2})`. -/
theorem miller_chord_neg_norm_field {K : Type*} [Field K]
    {a b x1 y1 x2 y2 xQ yQ : K}
    (hon1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hon2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (honQ : yQ ^ 2 = xQ ^ 3 + a * xQ + b)
    (hne : x2 - x1 ≠ 0) :
    let lam := (y2 - y1) / (x2 - x1)
    let x3 := lam ^ 2 - x1 - x2
    millerLine x1 y1 lam xQ yQ * millerLine x1 y1 lam xQ (-yQ) =
      -((xQ - x1) * (xQ - x2) * (xQ - x3)) := by
  dsimp only
  have hchord : (x2 - x1) * ((y2 - y1) / (x2 - x1)) = y2 - y1 :=
    mul_div_cancel₀ _ hne
  have hmul := miller_chord_neg_norm hon1 hon2 honQ hchord rfl
  have hmul' : (x2 - x1) * (millerLine x1 y1 ((y2 - y1) / (x2 - x1)) xQ yQ *
      millerLine x1 y1 ((y2 - y1) / (x2 - x1)) xQ (-yQ)) =
      (x2 - x1) * (-((xQ - x1) * (xQ - x2) * (xQ - (((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2)))) := by
    linear_combination hmul
  exact mul_left_cancel₀ hne hmul'

/-! ### Part 3: Divisor Zeros & Miller Rational Step `Q ↦ -Q` Norm Cancellation -/

/-- The Miller line vanishes at `P1 = (x1, y1)` and at `-(P1 + P2) = (x3, -y3)` where
    `y3 = lam * (x1 - x3) - y1`, and (multiplied by `x2 - x1`) at `P2 = (x2, y2)`. -/
theorem miller_line_divisor_zeros {R : Type*} [CommRing R]
    {x1 y1 x2 y2 lam x3 y3 : R}
    (hchord : (x2 - x1) * lam = y2 - y1)
    (hy3 : y3 = lam * (x1 - x3) - y1) :
    millerLine x1 y1 lam x1 y1 = 0 ∧
    (x2 - x1) * millerLine x1 y1 lam x2 y2 = 0 ∧
    millerLine x1 y1 lam x3 (-y3) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [millerLine]
  · simp only [millerLine]
    linear_combination -(x2 - x1) * hchord
  · simp only [millerLine]
    linear_combination -hy3

/-- Miller doubling-step rational function `g_{P,P}(Q) = ℓ_{P,P}(Q) / v_{[2]P}(Q)` satisfies
    `g_{P,P}(Q) * g_{P,P}(-Q) = -(xQ - x1)^2 / (xQ - x_{[2]P})` when `xQ ≠ x_{[2]P}`. -/
theorem miller_doubling_step_neg_norm {K : Type*} [Field K]
    {a b x1 y1 lam x3 xQ yQ : K}
    (hon1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (honQ : yQ ^ 2 = xQ ^ 3 + a * xQ + b)
    (htan : 2 * y1 * lam = 3 * x1 ^ 2 + a)
    (hx3 : x3 = lam ^ 2 - 2 * x1)
    (hv : xQ - x3 ≠ 0) :
    (millerLine x1 y1 lam xQ yQ / millerVert x3 xQ) *
      (millerLine x1 y1 lam xQ (-yQ) / millerVert x3 xQ) =
      -((xQ - x1) ^ 2) / (xQ - x3) := by
  have hnorm := miller_tangent_neg_norm hon1 honQ htan hx3
  simp only [millerVert]
  rw [div_mul_div_comm, hnorm, div_eq_div_iff (mul_ne_zero hv hv) hv]
  ring

/-- Miller addition-step rational function `g_{P1,P2}(Q) = ℓ_{P1,P2}(Q) / v_{P1+P2}(Q)` satisfies
    `g_{P1,P2}(Q) * g_{P1,P2}(-Q) = -(xQ - x1) * (xQ - x2) / (xQ - x_{P1+P2})`
    when `x1 ≠ x2` and `xQ ≠ x_{P1+P2}`. -/
theorem miller_addition_step_neg_norm {K : Type*} [Field K]
    {a b x1 y1 x2 y2 xQ yQ : K}
    (hon1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hon2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (honQ : yQ ^ 2 = xQ ^ 3 + a * xQ + b)
    (hne : x2 - x1 ≠ 0)
    (hv : xQ - (((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2) ≠ 0) :
    let lam := (y2 - y1) / (x2 - x1)
    let x3 := lam ^ 2 - x1 - x2
    (millerLine x1 y1 lam xQ yQ / millerVert x3 xQ) *
      (millerLine x1 y1 lam xQ (-yQ) / millerVert x3 xQ) =
      -((xQ - x1) * (xQ - x2)) / (xQ - x3) := by
  dsimp only
  have hnorm := miller_chord_neg_norm_field hon1 hon2 honQ hne
  dsimp only at hnorm
  simp only [millerVert]
  rw [div_mul_div_comm, hnorm, div_eq_div_iff (mul_ne_zero hv hv) hv]
  ring

end ECDLP.MillerWeilLines
