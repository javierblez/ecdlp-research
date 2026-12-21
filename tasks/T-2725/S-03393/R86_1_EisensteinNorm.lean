import Mathlib

namespace R86_1_EisensteinNorm

/-- Eisenstein norm `N(a + b*ω) = a^2 - a*b + b^2` where `ω^2 + ω + 1 = 0`. -/
def N (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

/-- Exact nonnegativity of the Eisenstein norm via `4*N(a,b) = (2a - b)^2 + 3*b^2`. -/
theorem eisenstein_norm_nonneg (a b : ℤ) : 0 ≤ N a b := by
  unfold N
  nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]

/-- Exact multiplicativity of the Eisenstein norm in `ℤ[ω]`:
`(a + b*ω)(c + d*ω) = (ac - bd) + (ad + bc - bd)*ω`. -/
theorem eisenstein_norm_mul (a b c d : ℤ) :
    N (a * c - b * d) (a * d + b * c - b * d) = N a b * N c d := by
  unfold N
  ring

/-- `G_6` automorphism invariance: multiplying by `ω` maps `(a, b) ↦ (-b, a - b)`
and preserves `N(a, b)`, and negation `(-a, -b)` preserves `N(a, b)`. -/
theorem eisenstein_g6_invariance (a b : ℤ) :
    N (-b) (a - b) = N a b ∧ N (-a) (-b) = N a b := by
  unfold N
  constructor <;> ring

end R86_1_EisensteinNorm
