import Mathlib.Tactic

namespace ECDLP.R327J0

/-- GLV Babai congruence: if `aᵢ + λ bᵢ ≡ 0` in `ZMod r`, then the
Babai residual `(k - c₁a₁ - c₂a₂, -(c₁b₁ + c₂b₂))` satisfies
`k₁ + λ k₂ ≡ k (mod r)`. -/
theorem glv_mod_congruence (r : ℕ) (lam a1 b1 a2 b2 c1 c2 k : ZMod r)
    (h1 : a1 + lam * b1 = 0) (h2 : a2 + lam * b2 = 0) :
    (k - c1 * a1 - c2 * a2) + lam * (-(c1 * b1 + c2 * b2)) = k := by
  linear_combination -c1 * h1 - c2 * h2

/-- Sharp Eisenstein/Euclidean norm inequality
`a² + b² ≤ 2(a² - ab + b²)` for all integers `a,b`. -/
theorem eisenstein_euclid_bound (a b : ℤ) :
    a ^ 2 + b ^ 2 ≤ 2 * (a ^ 2 - a * b + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

/-- Rewritten form of the determinant-based GLV congruence packaged with the
Eisenstein bound. -/
theorem main (r : ℕ) (lam a1 b1 a2 b2 c1 c2 k : ZMod r)
    (h1 : a1 + lam * b1 = 0) (h2 : a2 + lam * b2 = 0) :
    ((k - c1 * a1 - c2 * a2) + lam * (-(c1 * b1 + c2 * b2)) = k) ∧
    (∀ a b : ℤ, a ^ 2 + b ^ 2 ≤ 2 * (a ^ 2 - a * b + b ^ 2)) := by
  exact ⟨glv_mod_congruence r lam a1 b1 a2 b2 c1 c2 k h1 h2,
    eisenstein_euclid_bound⟩

end ECDLP.R327J0
