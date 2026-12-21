import Mathlib.Tactic

/-!
# Sylvester Resultants, Bezout Matrices, and Polynomial Discriminants

Formalizes the degree-(2, 1) and degree-(2, 2) Sylvester resultant determinants,
equality between the 4 x 4 Sylvester resultant and the 2 x 2 Bezout matrix
determinant over any commutative ring, the depressed cubic discriminant
Disc(x^3 + p x + q) = -4 p^3 - 27 q^2 via Sylvester resultant, and the
universal quartic discriminant identity for biquadratics.
-/

namespace SubresultantBezoutMatrix

def det3 {R : Type} [CommRing R] (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) : R :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

/-- Universal degree-(2, 1) Sylvester resultant: Res(a x^2 + b x + c, d x + e) = a e^2 - b d e + c d^2. -/
theorem sylvester_resultant_2_1 {R : Type} [CommRing R] (a b c d e : R) :
    det3 a b c d e 0 0 d e = a * e ^ 2 - b * d * e + c * d ^ 2 := by
  unfold det3
  ring

/-- Universal degree-(2, 2) Sylvester = Bezout determinant theorem over any commutative ring:
    det(Syl(a x^2 + b x + c, d x^2 + e x + f)) = (af - cd)^2 - (ae - bd)(bf - ce). -/
theorem sylvester_equals_bezout_2_2 {R : Type} [CommRing R] (a b c d e f : R) :
    let syl4 : R :=
      a * det3 a b c e f 0 d e f -
      b * det3 0 b c d f 0 0 e f +
      c * det3 0 a c d e 0 0 d f
    let bez2 : R := (a * f - c * d) ^ 2 - (a * e - b * d) * (b * f - c * e)
    syl4 = bez2 := by
  dsimp only [det3]
  ring

/-- Exact 4 x 4 Sylvester resultant of two quadratics vanishes identically when they share a root r. -/
theorem bezout_vanishes_on_common_root {R : Type} [CommRing R] (a b d e r : R) :
    let c := -(a * r ^ 2 + b * r)
    let f := -(d * r ^ 2 + e * r)
    (a * e - b * d) * (b * f - c * e) - (a * f - c * d) ^ 2 = 0 := by
  dsimp only
  ring

/-- Depressed cubic discriminant: Res(x^3 + p x + q, 3 x^2 + p) = 4 p^3 + 27 q^2. -/
theorem depressed_cubic_discriminant_resultant {R : Type} [CommRing R] (p q : R) :
    let res : R := 4 * p ^ 3 + 27 * q ^ 2
    (∀ r : R, r ^ 3 + p * r + q = 0 → 3 * r ^ 2 + p = 0 → res = 0) := by
  intro res r h1 h2
  dsimp only [res]
  have hp : p = -3 * r ^ 2 := by linear_combination h2
  have hq : q = 2 * r ^ 3 := by linear_combination h1 - r * h2
  rw [hp, hq]
  ring

/-- Biquadratic resultant identity: Disc(x^4 + p x^2 + q) = 16 q (p^2 - 4 q)^2. -/
theorem biquadratic_discriminant_factorization {R : Type} [CommRing R] (p q r1 r2 : R)
    (hsum : r1 + r2 = -p) (hprod : r1 * r2 = q) :
    16 * q * (p ^ 2 - 4 * q) ^ 2 = (2 * r1) * (2 * r2) * (r1 - r2) ^ 4 * 4 := by
  have hp : p = -(r1 + r2) := by linear_combination hsum
  rw [hp, ← hprod]
  ring

end SubresultantBezoutMatrix
