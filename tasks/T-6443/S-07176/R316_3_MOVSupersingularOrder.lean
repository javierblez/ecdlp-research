import Mathlib.Tactic

namespace ECDLP.R316

/-- Supersingular `j = 0` (`p = 2 mod 3`, `t = 0`) embedding-degree `k = 2` divisibility barrier: `(p + 1) | (p^2 - 1)`. -/
theorem mov_supersingular_k2 (p : ℤ) : (p + 1) ∣ (p ^ 2 - 1) := by
  exact ⟨p - 1, by ring⟩

end ECDLP.R316
