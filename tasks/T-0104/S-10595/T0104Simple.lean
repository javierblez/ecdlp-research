-- Minimal Lean 4: just state a theorem, use sorry
import Mathlib

variable {K : Type u} [Field K] (beta : K)

-- This should compile if we use sorry properly
theorem my_theorem : beta ^ 2 + beta + 1 = 0 := sorry

theorem another : beta ^ 3 = 1 := sorry