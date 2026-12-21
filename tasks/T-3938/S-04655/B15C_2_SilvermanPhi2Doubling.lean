import Mathlib.Tactic.Ring

namespace B15C_2

/-- Silverman's doubling X-numerator `φ_2(a, b, x) = x^4 - 2*a*x^2 - 8*b*x + a^2`. -/
def phi2 {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2

def psi3 {R : Type*} [CommRing R] (a b x : R) : R :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

/-- Silverman AEC Theorem III.3.6 doubling `x`-coordinate identity over ANY `CommRing R`:
    on `y^2 = x^3 + a*x + b`, `φ_2(x)` equals BOTH the Jacobian doubling X-numerator
    `(3*x^2 + a)^2 - 8*x*y^2` AND `x * ψ_2^2 - ψ_3(x)` (proving `x([2]P) = x - ψ_3 / ψ_2^2`). -/
theorem silverman_phi2_identities {R : Type*} [CommRing R] (a b x y : R)
    (h : y ^ 2 = x ^ 3 + a * x + b) :
    ((3 * x ^ 2 + a) ^ 2 - 8 * x * y ^ 2 = phi2 a b x) ∧
    (x * (2 * y) ^ 2 - psi3 a b x = phi2 a b x) := by
  unfold phi2 psi3
  constructor
  · rw [h]; ring
  · calc x * (2 * y) ^ 2 - (3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2)
        = 4 * x * y ^ 2 - (3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2) := by ring
      _ = 4 * x * (x ^ 3 + a * x + b) - (3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2) := by rw [h]
      _ = x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2 := by ring

/-- Exact polynomial Bézout resultant identity connecting `φ_2(x)` and `f(x) = x^3 + a*x + b`:
    `B^2 * φ_2(x) + (8*x*B^2 - A^2*f - 2*A*D) * f = (4*a^3 + 27*b^2)^2` where `A = 18*a*x - 27*b`,
    `B = 6*a*x^2 - 9*b*x + 4*a^2`, `D = 4*a^3 + 27*b^2`. Proves directly that any common root of
    `φ_2(x) = 0` and `x^3 + ax + b = 0` forces `(4*a^3 + 27*b^2)^2 = 0` (singular curve!). -/
theorem phi2_curve_bezout_discriminant {R : Type*} [CommRing R] (a b x : R) :
    let f := x ^ 3 + a * x + b
    let A := 18 * a * x - 27 * b
    let B := 6 * a * x ^ 2 - 9 * b * x + 4 * a ^ 2
    let D := 4 * a ^ 3 + 27 * b ^ 2
    B ^ 2 * phi2 a b x + (8 * x * B ^ 2 - A ^ 2 * f - 2 * A * D) * f = D ^ 2 := by
  unfold phi2
  dsimp only
  ring

end B15C_2
