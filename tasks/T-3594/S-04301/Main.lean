import Mathlib

namespace PastaCycle

/-- Prime-gap relation for a Pasta 2-cycle, linking `p - q` to the Frobenius
trace `t_p = p + 1 - q`. -/
theorem pasta_cycle_prime_gap (p q : ℤ) : p - q = (p + 1 - q) - 1 := by
  ring

end PastaCycle
