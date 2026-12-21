import Mathlib

namespace T0104_R104_1

/-- Sextic-twist Cornacchia norm invariance over `ℤ`:
Multiplying an Eisenstein Frobenius element by the primitive 6th root of unity `ζ_6 = (1 + √(-3))/2`
maps `(a, b)` to `((a + 3b)/2, (a - b)/2)` and `((a - 3b)/2, (a + b)/2)`, preserving `4p = a² + 3b²`. -/
theorem sextic_twist_norm_identities (p a b : ℤ) (h : 4 * p = a ^ 2 + 3 * b ^ 2) :
    16 * p = (a + 3 * b) ^ 2 + 3 * (a - b) ^ 2 ∧
    16 * p = (a - 3 * b) ^ 2 + 3 * (a + b) ^ 2 := by
  constructor <;> linarith

/-- Zero-sum relation among the 3 positive-oriented cubic-twist traces:
`2 * a - (a + 3b) - (a - 3b) = 0`. -/
theorem cubic_twist_trace_zero_sum (a b : ℤ) :
    2 * a - (a + 3 * b) - (a - 3 * b) = 0 := by
  ring

end T0104_R104_1
