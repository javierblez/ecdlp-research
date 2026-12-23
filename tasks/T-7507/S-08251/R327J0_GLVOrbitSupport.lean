import Mathlib.Tactic

namespace ECDLP.R327J0

/-- Sharp Eisenstein/Euclidean norm inequality used for the GLV basis bound:
`a² + b² ≤ 2(a² - ab + b²)`. -/
theorem eisenstein_euclid_bound (a b : ℤ) :
    a ^ 2 + b ^ 2 ≤ 2 * (a ^ 2 - a * b + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

/-- GLV Babai congruence on `ZMod r`: if two basis vectors satisfy
`aᵢ + λ bᵢ = 0`, then the Babai residual coefficients satisfy
`k₁ + λ k₂ = k`. -/
theorem glv_mod_congruence (r : ℕ) (lam a1 b1 a2 b2 c1 c2 k : ZMod r)
    (h1 : a1 + lam * b1 = 0) (h2 : a2 + lam * b2 = 0) :
    (k - c1 * a1 - c2 * a2) + lam * (-(c1 * b1 + c2 * b2)) = k := by
  linear_combination -c1 * h1 - c2 * h2

/-- Packaged GLV orbit/scaling support: the Eisenstein Euclidean inequality
and the exact Babai congruence. -/
theorem main (r : ℕ) (lam a1 b1 a2 b2 c1 c2 k : ZMod r)
    (h1 : a1 + lam * b1 = 0) (h2 : a2 + lam * b2 = 0) :
    (∀ a b : ℤ, a ^ 2 + b ^ 2 ≤ 2 * (a ^ 2 - a * b + b ^ 2)) ∧
    ((k - c1 * a1 - c2 * a2) + lam * (-(c1 * b1 + c2 * b2)) = k) := by
  exact ⟨eisenstein_euclid_bound,
    glv_mod_congruence r lam a1 b1 a2 b2 c1 c2 k h1 h2⟩

end ECDLP.R327J0
