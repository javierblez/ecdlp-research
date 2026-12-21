import Mathlib.Tactic.Ring

namespace R189_j0_1

def fp2_norm (a b : ℤ) : ℤ := a ^ 2 + b ^ 2

/-- Multiplicativity of the F_{p^2} = F_p[u]/(u^2 + 1) norm used in BN254/BLS12-381 pairings. -/
theorem fp2_norm_mul (a b c d : ℤ) :
    fp2_norm (a * c - b * d) (a * d + b * c) = fp2_norm a b * fp2_norm c d := by
  unfold fp2_norm
  ring

end R189_j0_1
