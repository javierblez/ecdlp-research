import Mathlib.Tactic

namespace ECDLP.R360J0

/-- The 12th cyclotomic polynomial `Φ₁₂(p) = p⁴ - p² + 1`. -/
def phi12 (p : ℤ) : ℤ :=
  p ^ 4 - p ^ 2 + 1

/-- `ECDLP.R360J0.H1`: the exact final-exponentiation factorization
`p¹² - 1 = (p⁶ - 1)(p² + 1) Φ₁₂(p)`. -/
theorem H1 (p : ℤ) :
    p ^ 12 - 1 = (p ^ 6 - 1) * (p ^ 2 + 1) * phi12 p := by
  unfold phi12
  ring

/-- Expanded cyclotomic-quotient form
`p¹² - 1 = (p⁶ - 1)(p² + 1)(p⁴ - p² + 1)`. -/
theorem final_exp_split (p : ℤ) :
    p ^ 12 - 1 = (p ^ 6 - 1) * (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1) := by
  simpa [phi12] using H1 p

end ECDLP.R360J0
