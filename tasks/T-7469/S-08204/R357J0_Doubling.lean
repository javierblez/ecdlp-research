import Mathlib.Tactic

namespace ECDLP.R357J0

section Doubling

variable {R : Type*} [CommRing R]

/-- Doubling numerator `φ₂(b,x) = x⁴ - 8 b x` on `E_b : y² = x³ + b`. -/
def phi2 (b x : R) : R :=
  x ^ 4 - 8 * b * x

/-- `4`-division polynomial factor `f₄(b,x) = x⁶ + 20 b x³ - 8 b²`. -/
def f4 (b x : R) : R :=
  x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2

/-- `ECDLP.R357J0.H1`: on `E_b : y² = x³ + b` in any commutative ring,
`(3x²)² - 8xy² = x⁴ - 8bx = φ₂(b,x)`. -/
theorem H1 (x y b : R) (h : y ^ 2 = x ^ 3 + b) :
    (3 * x ^ 2) ^ 2 - 8 * x * y ^ 2 = x ^ 4 - 8 * b * x := by
  rw [h]
  ring

/-- `φ₂` form of the same doubling numerator identity. -/
theorem H1_phi2 (x y b : R) (h : y ^ 2 = x ^ 3 + b) :
    (3 * x ^ 2) ^ 2 - 8 * x * y ^ 2 = phi2 b x := by
  unfold phi2
  exact H1 x y b h

end Doubling

end ECDLP.R357J0
