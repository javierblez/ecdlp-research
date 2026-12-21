import Mathlib.Tactic.Ring

namespace R196_j0_1

/-- Exact final-exponentiation cyclotomic splitting for embedding degree k = 12 (BN254/BLS12-381):
    p^12 - 1 = (p^6 - 1) * (p^2 + 1) * (p^4 - p^2 + 1). -/
theorem final_exp_k12_split (p : ℤ) :
    p ^ 12 - 1 = (p ^ 6 - 1) * (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1) := by
  ring

end R196_j0_1
