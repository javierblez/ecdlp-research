import Mathlib

open WeierstrassCurve

namespace VeluPairSum

/-- Generic short Weierstrass curve `y² = x³ + a x + b`. -/
def shortCurveGen (R : Type*) [CommRing R] (a b : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

/-- Pair-sum identity behind the trace representation of the Vélu X-coordinate:
`x(P+Q) + x(P-Q) = 2 x_Q + 2 ((3 x_Q² + a)/(x-x_Q) + 2 y_Q²/(x-x_Q)²)`. -/
theorem pair_sum_x_eq {F : Type*} [Field F] [DecidableEq F] (a b x y xQ yQ : F)
    (hP : y ^ 2 = x ^ 3 + a * x + b)
    (hQ : yQ ^ 2 = xQ ^ 3 + a * xQ + b)
    (hx : x ≠ xQ) :
    Affine.addX (shortCurveGen F a b) x xQ
        (Affine.slope (shortCurveGen F a b) x xQ y yQ) +
      Affine.addX (shortCurveGen F a b) x xQ
        (Affine.slope (shortCurveGen F a b) x xQ y (-yQ)) =
      2 * xQ + 2 * ((3 * xQ ^ 2 + a) / (x - xQ) + (2 * yQ ^ 2) / (x - xQ) ^ 2) := by
  let W := shortCurveGen F a b
  have hx' : x - xQ ≠ 0 := sub_ne_zero.mpr hx
  have hs1 : Affine.slope W x xQ y yQ = (y - yQ) / (x - xQ) :=
    Affine.slope_of_X_ne hx
  have hs2 : Affine.slope W x xQ y (-yQ) = (y + yQ) / (x - xQ) := by
    have : y - -yQ = y + yQ := by ring
    rw [Affine.slope_of_X_ne hx]
    simp
  change Affine.addX W x xQ (Affine.slope W x xQ y yQ) +
      Affine.addX W x xQ (Affine.slope W x xQ y (-yQ)) =
      2 * xQ + 2 * ((3 * xQ ^ 2 + a) / (x - xQ) + (2 * yQ ^ 2) / (x - xQ) ^ 2)
  rw [hs1, hs2]
  simp only [Affine.addX, W, shortCurveGen, zero_mul, add_zero]
  field_simp [hx']
  ring_nf
  rw [hP, hQ]
  ring

/-- Pair-sum identity behind the trace representation of the Vélu Y-coordinate:
`y(P+Q) + y(P-Q) = -2 y ((3 x_Q² + a)/(x-x_Q)² + 4 y_Q²/(x-x_Q)³)`. -/
theorem pair_sum_y_eq {F : Type*} [Field F] [DecidableEq F] (a b x y xQ yQ : F)
    (hP : y ^ 2 = x ^ 3 + a * x + b)
    (hQ : yQ ^ 2 = xQ ^ 3 + a * xQ + b)
    (hx : x ≠ xQ) :
    Affine.addY (shortCurveGen F a b) x xQ y
        (Affine.slope (shortCurveGen F a b) x xQ y yQ) +
      Affine.addY (shortCurveGen F a b) x xQ y
        (Affine.slope (shortCurveGen F a b) x xQ y (-yQ)) =
      -2 * y * ((3 * xQ ^ 2 + a) / (x - xQ) ^ 2 +
        2 * (2 * yQ ^ 2) / (x - xQ) ^ 3) := by
  let W := shortCurveGen F a b
  have hx' : x - xQ ≠ 0 := sub_ne_zero.mpr hx
  have hs1 : Affine.slope W x xQ y yQ = (y - yQ) / (x - xQ) :=
    Affine.slope_of_X_ne hx
  have hs2 : Affine.slope W x xQ y (-yQ) = (y + yQ) / (x - xQ) := by
    have : y - -yQ = y + yQ := by ring
    rw [Affine.slope_of_X_ne hx]
    simp
  change Affine.addY W x xQ y (Affine.slope W x xQ y yQ) +
      Affine.addY W x xQ y (Affine.slope W x xQ y (-yQ)) =
      -2 * y * ((3 * xQ ^ 2 + a) / (x - xQ) ^ 2 +
        2 * (2 * yQ ^ 2) / (x - xQ) ^ 3)
  rw [hs1, hs2]
  simp only [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX, W,
    shortCurveGen, zero_mul, add_zero, sub_zero]
  field_simp [hx']
  ring_nf
  have hy3 : y ^ 3 = y * (x ^ 3 + a * x + b) := by
    rw [show y ^ 3 = y * y ^ 2 by ring, hP]
  rw [hy3, hQ]
  ring

end VeluPairSum
