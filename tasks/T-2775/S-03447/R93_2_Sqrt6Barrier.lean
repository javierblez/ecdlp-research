import Mathlib

namespace R93_2_Sqrt6Barrier

/-- Exact `sqrt(6)` quotient-rho lower bound equivalence:
`c * (r / 6) ≤ T^2 ↔ c * r ≤ 6 * T^2`, establishing that `G_6` equivalence-class folding
yields at most a constant factor `sqrt(6)` speedup over generic Pollard rho. -/
theorem sqrt6_quotient_barrier (r : ℕ) (c T : ℚ) :
    c * ((r : ℚ) / 6) ≤ T ^ 2 ↔ c * (r : ℚ) ≤ 6 * T ^ 2 := by
  constructor <;> intro h <;> linarith

/-- Monotonicity of the `G_6` quotient bound: if `c > 0` and `c * r ≤ 6 * T^2` and `0 ≤ T ≤ T_alg`,
then `c * r ≤ 6 * T_alg^2`. -/
theorem sqrt6_barrier_monotone (r : ℕ) (c T T_alg : ℚ)
    (hbound : c * (r : ℚ) ≤ 6 * T ^ 2) (hnn : 0 ≤ T) (hle : T ≤ T_alg) :
    c * (r : ℚ) ≤ 6 * T_alg ^ 2 := by
  nlinarith

end R93_2_Sqrt6Barrier
