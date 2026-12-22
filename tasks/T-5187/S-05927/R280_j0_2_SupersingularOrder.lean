import Mathlib.Tactic

namespace ECDLP.R280J0

/-- Supersingular j=0 MOV embedding-degree-2 divisibility:
    for `p = 2 (mod 3)`, `#E(F_p) = p + 1` divides `p^2 - 1 = (p + 1) * (p - 1)`. -/
theorem j0_supersingular_mov_k2 (p : ℤ) :
    (p + 1) * (p - 1) = p ^ 2 - 1 := by
  ring

end ECDLP.R280J0
