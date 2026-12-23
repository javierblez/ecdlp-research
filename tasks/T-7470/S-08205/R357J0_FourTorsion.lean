import Mathlib.Tactic

namespace ECDLP.R357J0

section FourTorsion

variable {R : Type*} [CommRing R]

/-- Doubling numerator `φ₂(b,x) = x⁴ - 8 b x`. -/
def phi2 (b x : R) : R :=
  x ^ 4 - 8 * b * x

/-- `4`-division polynomial factor `f₄(b,x) = x⁶ + 20 b x³ - 8 b²`. -/
def f4 (b x : R) : R :=
  x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2

/-- `ECDLP.R357J0.H2`: on `E_b : y² = x³ + b` in any commutative ring,
the perfect-square identity `φ₂³ + b (4 y²)³ = f₄²` holds. -/
theorem H2 (b x y : R) (h : y ^ 2 = x ^ 3 + b) :
    phi2 b x ^ 3 + b * (4 * y ^ 2) ^ 3 = f4 b x ^ 2 := by
  unfold phi2 f4
  rw [h]
  ring

end FourTorsion

end ECDLP.R357J0
