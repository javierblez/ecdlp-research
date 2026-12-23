import Mathlib.Tactic

namespace ECDLP.R357J0

section Synthesis

variable {R : Type*} [CommRing R]

/-- Doubling numerator `φ₂(b,x) = x⁴ - 8 b x`. -/
def phi2 (b x : R) : R :=
  x ^ 4 - 8 * b * x

/-- `4`-division polynomial factor `f₄(b,x) = x⁶ + 20 b x³ - 8 b²`. -/
def f4 (b x : R) : R :=
  x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2

/-- Doubling numerator identity from T-7469. -/
theorem H1 (x y b : R) (h : y ^ 2 = x ^ 3 + b) :
    (3 * x ^ 2) ^ 2 - 8 * x * y ^ 2 = x ^ 4 - 8 * b * x := by
  rw [h]
  ring

/-- 4-division perfect-square identity from T-7470. -/
theorem H2 (b x y : R) (h : y ^ 2 = x ^ 3 + b) :
    phi2 b x ^ 3 + b * (4 * y ^ 2) ^ 3 = f4 b x ^ 2 := by
  unfold phi2 f4
  rw [h]
  ring

/-- `ECDLP.R357J0.H3`: if `ω³ - 1 = q p` over `ℤ`, then `p` divides both
the CM equivariance difference of `φ₂` and the CM invariance difference of
`f₄`. -/
theorem H3 (p q b x ω : ℤ) (h : ω ^ 3 - 1 = q * p) :
    p ∣ (phi2 b (ω * x) - ω * phi2 b x) ∧
    p ∣ (f4 b (ω * x) - f4 b x) := by
  constructor
  · refine ⟨ω * x ^ 4 * q, ?_⟩
    have hdiff : phi2 b (ω * x) - ω * phi2 b x =
        ω * x ^ 4 * (ω ^ 3 - 1) := by
      unfold phi2
      ring
    rw [hdiff, h]
    ring
  · refine ⟨q * ((ω ^ 3 + 1) * x ^ 6 + 20 * b * x ^ 3), ?_⟩
    have hdiff : f4 b (ω * x) - f4 b x =
        (ω ^ 3 - 1) * ((ω ^ 3 + 1) * x ^ 6 + 20 * b * x ^ 3) := by
      unfold f4
      ring
    rw [hdiff, h]
    ring

/-- `ECDLP.R357J0.main`: packaged synthesis of the doubling numerator
identity, the 4-torsion perfect-square identity, and the CM omega
equivariance/invariance divisibilities. -/
theorem main (p q b x y ω : ℤ) (hy : y ^ 2 = x ^ 3 + b)
    (hω : ω ^ 3 - 1 = q * p) :
    ((3 * x ^ 2) ^ 2 - 8 * x * y ^ 2 = x ^ 4 - 8 * b * x) ∧
    (phi2 b x ^ 3 + b * (4 * y ^ 2) ^ 3 = f4 b x ^ 2) ∧
    p ∣ (phi2 b (ω * x) - ω * phi2 b x) ∧
    p ∣ (f4 b (ω * x) - f4 b x) := by
  exact ⟨H1 x y b hy, H2 b x y hy, H3 p q b x ω hω⟩

end Synthesis

end ECDLP.R357J0
