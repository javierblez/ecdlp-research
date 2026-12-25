import Mathlib.Tactic

/-!
# T-8551 (ECDLP.R407J0.H3): collinear distortion and Frobenius eigenspace algebra

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) in namespace
`ECDLP.R407J0`.  For any commutative ring, whenever `y^2 = x^3 + b` and
`ω^2 + ω + 1 = 0`, proves that `(ω x, y)` and `(ω^2 x, y)` lie on `E_b`,
`x + ω x + ω^2 x = 0`, `(2ω+1)^2 = -3`, and
`2ω^2 + 1 = -(2ω+1)`.
-/

namespace ECDLP.R407J0

/-- **T-8551 target theorem `ECDLP.R407J0.H3`**: distortion-map curve
preservation and Eisenstein/Frobenius algebra identities. -/
theorem H3 {R : Type*} [CommRing R] (b x y ω : R)
    (hω : ω ^ 2 + ω + 1 = 0)
    (hy : y ^ 2 = x ^ 3 + b) :
    (y ^ 2 = (ω * x) ^ 3 + b) ∧
    (y ^ 2 = (ω ^ 2 * x) ^ 3 + b) ∧
    (x + ω * x + ω ^ 2 * x = 0) ∧
    ((2 * ω + 1) ^ 2 = -3) ∧
    (2 * ω ^ 2 + 1 = -(2 * ω + 1)) := by
  have hω3 : ω ^ 3 = 1 := by
    have h : ω ^ 3 = 1 + (ω - 1) * (ω ^ 2 + ω + 1) := by ring
    rw [h, hω]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hy, mul_pow, hω3]
    ring
  · rw [hy, mul_pow]
    have hω6 : (ω ^ 2) ^ 3 = 1 := by
      calc
        (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
        _ = 1 := by rw [hω3]; ring
    rw [hω6]
    ring
  · linear_combination x * hω
  · linear_combination 4 * hω
  · linear_combination 2 * hω

end ECDLP.R407J0
