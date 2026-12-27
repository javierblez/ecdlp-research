import Mathlib.Tactic

/-!
# T-9826: Quadratic Twist Isomorphism `E_{a,b} -> E_{a d^2, b d^3}`, `j`-Invariant Invariance, and Chord-Addition Equivariance

Over any field `K` (`[Field K]`), consider the short Weierstrass curve
`E_{a,b} : y^2 = x^3 + a*x + b` and its quadratic twist
`E_{a*d^2, b*d^3} : Y^2 = X^3 + a*d^2*X + b*d^3`.
When `delta^2 = d` with `delta != 0`, the twist isomorphism is
`theta_delta(x, y) = (delta^2 * x, delta^3 * y)`.

This file proves, with zero `sorry` and zero custom axioms:
1. Twist curve soundness (plus invertibility and negation-equivariance).
2. Discriminant scaling `disc0(a*d^2, b*d^3) = d^6 * disc0(a, b)` and
   `j`-invariant invariance `jInv(a*d^2, b*d^3) = jInv(a, b)` for `d != 0` and `disc0(a, b) != 0`.
3. Affine chord-addition equivariance `x3' = delta^2 * x3` and `y3' = delta^3 * y3`
   for `x1 != x2` and `delta != 0` (plus tangent-doubling equivariance).
-/

namespace ECDLP.QuadraticTwist

section Definitions

variable {K : Type*} [Field K]

/-- Affine curve predicate for short Weierstrass curve `E_{a,b} : y^2 = x^3 + a*x + b`. -/
def OnCurve (a b x y : K) : Prop :=
  y ^ 2 = x ^ 3 + a * x + b

/-- `x`-coordinate of the quadratic twist isomorphism `theta_delta(x, y) = (delta^2 * x, delta^3 * y)`. -/
def twistX (δ x : K) : K :=
  δ ^ 2 * x

/-- `y`-coordinate of the quadratic twist isomorphism `theta_delta(x, y) = (delta^2 * x, delta^3 * y)`. -/
def twistY (δ y : K) : K :=
  δ ^ 3 * y

/-- Normalized discriminant `Delta_0(a, b) = 4*a^3 + 27*b^2`. -/
def disc0 (a b : K) : K :=
  4 * a ^ 3 + 27 * b ^ 2

/-- Elliptic curve `j`-invariant `j(a, b) = 1728 * 4 * a^3 / Delta_0(a, b)`. -/
def jInv (a b : K) : K :=
  1728 * (4 * a ^ 3) / disc0 a b

/-- Affine chord-addition slope `lambda = (y2 - y1) / (x2 - x1)`. -/
def chordSlope (x1 y1 x2 y2 : K) : K :=
  (y2 - y1) / (x2 - x1)

/-- Affine chord-addition `x`-coordinate `x3 = lambda^2 - x1 - x2`. -/
def chordX (x1 y1 x2 y2 : K) : K :=
  (chordSlope x1 y1 x2 y2) ^ 2 - x1 - x2

/-- Affine chord-addition `y`-coordinate `y3 = lambda * (x1 - x3) - y1`. -/
def chordY (x1 y1 x2 y2 : K) : K :=
  chordSlope x1 y1 x2 y2 * (x1 - chordX x1 y1 x2 y2) - y1

/-- Affine tangent-doubling slope `lambda_dbl = (3*x^2 + a) / (2*y)`. -/
def dblSlope (a x y : K) : K :=
  (3 * x ^ 2 + a) / (2 * y)

/-- Affine tangent-doubling `x`-coordinate. -/
def dblX (a x y : K) : K :=
  (dblSlope a x y) ^ 2 - 2 * x

/-- Affine tangent-doubling `y`-coordinate. -/
def dblY (a x y : K) : K :=
  dblSlope a x y * (x - dblX a x y) - y

end Definitions

section CurveSoundness

variable {K : Type*} [Field K]

/-- **Theorem 1 (Twist Curve Soundness):** For `delta^2 = d` and `y^2 = x^3 + a*x + b`,
`(delta^3 * y)^2 = (delta^2 * x)^3 + (a * d^2) * (delta^2 * x) + b * d^3`. -/
theorem twist_curve_sound {a b d δ x y : K}
    (hδ : δ ^ 2 = d) (hon : y ^ 2 = x ^ 3 + a * x + b) :
    (δ ^ 3 * y) ^ 2 = (δ ^ 2 * x) ^ 3 + (a * d ^ 2) * (δ ^ 2 * x) + b * d ^ 3 := by
  rw [← hδ]
  calc
    (δ ^ 3 * y) ^ 2 = δ ^ 6 * y ^ 2 := by ring
    _ = δ ^ 6 * (x ^ 3 + a * x + b) := by rw [hon]
    _ = (δ ^ 2 * x) ^ 3 + (a * (δ ^ 2) ^ 2) * (δ ^ 2 * x) + b * (δ ^ 2) ^ 3 := by ring

/-- Packaged curve soundness: `theta_delta` maps `E_{a,b}` into `E_{a*d^2, b*d^3}`. -/
theorem twist_maps_curve {a b d δ x y : K}
    (hδ : δ ^ 2 = d) (hon : OnCurve a b x y) :
    OnCurve (a * d ^ 2) (b * d ^ 3) (twistX δ x) (twistY δ y) :=
  twist_curve_sound hδ hon

/-- Negation-equivariance of the quadratic twist map: `theta_delta(x, -y) = -theta_delta(x, y)`. -/
theorem twist_neg_equivariant (δ x y : K) :
    twistX δ x = twistX δ x ∧ twistY δ (-y) = -twistY δ y := by
  constructor
  · rfl
  · unfold twistY
    ring

/-- Two-sided invertibility of `theta_delta` for `delta != 0`: `theta_{delta^-1} ∘ theta_delta = id`. -/
theorem twist_left_inv {δ : K} (hδ : δ ≠ 0) (x y : K) :
    twistX δ⁻¹ (twistX δ x) = x ∧ twistY δ⁻¹ (twistY δ y) = y := by
  unfold twistX twistY
  constructor
  · field_simp [hδ]
  · field_simp [hδ]

end CurveSoundness

section DiscriminantAndJInvariant

variable {K : Type*} [Field K]

/-- **Theorem 2a (Discriminant Scaling):** `Delta_0(a*d^2, b*d^3) = d^6 * Delta_0(a, b)`. -/
theorem disc0_twist (a b d : K) :
    disc0 (a * d ^ 2) (b * d ^ 3) = d ^ 6 * disc0 a b := by
  unfold disc0
  ring

/-- **Theorem 2b (`j`-Invariant Invariance):** For `d != 0` and `Delta_0(a, b) != 0`,
`j(a*d^2, b*d^3) = j(a, b)`. -/
theorem jInv_twist {a b d : K} (hd : d ≠ 0) (hΔ : disc0 a b ≠ 0) :
    jInv (a * d ^ 2) (b * d ^ 3) = jInv a b := by
  unfold jInv
  rw [disc0_twist]
  have hd6 : d ^ 6 ≠ 0 := pow_ne_zero 6 hd
  field_simp [hΔ, hd6]

end DiscriminantAndJInvariant

section ChordAdditionEquivariance

variable {K : Type*} [Field K]

/-- Slope scaling under `theta_delta`: `lambda' = delta * lambda` for `x1 != x2` and `delta != 0`. -/
theorem chordSlope_twist {x1 y1 x2 y2 δ : K} (hx : x1 ≠ x2) (hδ : δ ≠ 0) :
    chordSlope (δ ^ 2 * x1) (δ ^ 3 * y1) (δ ^ 2 * x2) (δ ^ 3 * y2) =
      δ * chordSlope x1 y1 x2 y2 := by
  have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr hx.symm
  have hdx' : δ ^ 2 * x2 - δ ^ 2 * x1 ≠ 0 := by
    rw [← mul_sub]
    exact mul_ne_zero (pow_ne_zero 2 hδ) hdx
  unfold chordSlope
  field_simp [hdx, hdx']

/-- **Theorem 3a (Chord-Addition `x`-Equivariance):** `x3' = delta^2 * x3`. -/
theorem chordX_twist {x1 y1 x2 y2 δ : K} (hx : x1 ≠ x2) (hδ : δ ≠ 0) :
    chordX (δ ^ 2 * x1) (δ ^ 3 * y1) (δ ^ 2 * x2) (δ ^ 3 * y2) =
      δ ^ 2 * chordX x1 y1 x2 y2 := by
  unfold chordX
  rw [chordSlope_twist hx hδ]
  ring

/-- **Theorem 3b (Chord-Addition `y`-Equivariance):** `y3' = delta^3 * y3`. -/
theorem chordY_twist {x1 y1 x2 y2 δ : K} (hx : x1 ≠ x2) (hδ : δ ≠ 0) :
    chordY (δ ^ 2 * x1) (δ ^ 3 * y1) (δ ^ 2 * x2) (δ ^ 3 * y2) =
      δ ^ 3 * chordY x1 y1 x2 y2 := by
  unfold chordY
  rw [chordSlope_twist hx hδ, chordX_twist hx hδ]
  ring

/-- **Theorem 3 (Combined Chord-Addition Equivariance in Direct `let` Form):**
Matches the exact expanded chord-addition formulas for `lambda, x3, y3` and `lambda', x3', y3'`. -/
theorem chord_add_equivariant {x1 y1 x2 y2 δ : K} (hx : x1 ≠ x2) (hδ : δ ≠ 0) :
    let lam := (y2 - y1) / (x2 - x1)
    let x3 := lam ^ 2 - x1 - x2
    let y3 := lam * (x1 - x3) - y1
    let lam' := (δ ^ 3 * y2 - δ ^ 3 * y1) / (δ ^ 2 * x2 - δ ^ 2 * x1)
    let x3' := lam' ^ 2 - δ ^ 2 * x1 - δ ^ 2 * x2
    let y3' := lam' * (δ ^ 2 * x1 - x3') - δ ^ 3 * y1
    x3' = δ ^ 2 * x3 ∧ y3' = δ ^ 3 * y3 := by
  exact ⟨chordX_twist hx hδ, chordY_twist hx hδ⟩

/-- **Bonus (Tangent-Doubling Slope Scaling):** `lambda_dbl' = delta * lambda_dbl`
when `delta^2 = d`, `delta != 0`, and `2*y != 0`. -/
theorem dblSlope_twist {a d δ x y : K}
    (hδ2 : δ ^ 2 = d) (hδ : δ ≠ 0) (hy : 2 * y ≠ 0) :
    dblSlope (a * d ^ 2) (δ ^ 2 * x) (δ ^ 3 * y) = δ * dblSlope a x y := by
  have hy' : 2 * (δ ^ 3 * y) ≠ 0 := by
    have hmul : 2 * (δ ^ 3 * y) = δ ^ 3 * (2 * y) := by ring
    rw [hmul]
    exact mul_ne_zero (pow_ne_zero 3 hδ) hy
  rw [← hδ2]
  unfold dblSlope
  field_simp [hy, hy']

/-- **Bonus (Tangent-Doubling Equivariance):** `theta_delta(2*P) = 2 * theta_delta(P)`
for `delta^2 = d`, `delta != 0`, and `2*y != 0`. -/
theorem dbl_equivariant {a d δ x y : K}
    (hδ2 : δ ^ 2 = d) (hδ : δ ≠ 0) (hy : 2 * y ≠ 0) :
    dblX (a * d ^ 2) (δ ^ 2 * x) (δ ^ 3 * y) = δ ^ 2 * dblX a x y ∧
      dblY (a * d ^ 2) (δ ^ 2 * x) (δ ^ 3 * y) = δ ^ 3 * dblY a x y := by
  have hslope := dblSlope_twist (a := a) (x := x) hδ2 hδ hy
  have hx : dblX (a * d ^ 2) (δ ^ 2 * x) (δ ^ 3 * y) = δ ^ 2 * dblX a x y := by
    unfold dblX
    rw [hslope]
    ring
  constructor
  · exact hx
  · unfold dblY
    rw [hslope, hx]
    ring

end ChordAdditionEquivariance

end ECDLP.QuadraticTwist
