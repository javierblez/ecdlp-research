import Mathlib.Tactic.Ring

namespace B01C_2

def eisNorm (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

/-- For Frobenius `π = c + dω` with `p = N(π)`, the curve order `N(π - 1)` equals `p + 1 - t`
    with exact Frobenius trace `t = 2c - d`. -/
theorem j0_frobenius_order_law (c d : ℤ) :
    eisNorm (c - 1) d = eisNorm c d + 1 - (2 * c - d) := by
  unfold eisNorm
  ring

/-- Cornacchia prime-splitting identity linking Frobenius coordinates `(c, d)` to trace `t = 2c - d`:
    `4 * N(π) = t^2 + 3 * d^2`. -/
theorem j0_frobenius_cornacchia (c d : ℤ) :
    4 * eisNorm c d = (2 * c - d) ^ 2 + 3 * d ^ 2 := by
  unfold eisNorm
  ring

/-- Complete sextic-twist order conservation on `j = 0`: summing `#E_u(F_p) = N(π - u)` over all
    6 Eisenstein units `u ∈ {1, -1, ω, -ω, 1+ω, -(1+ω)}` yields exactly `6 * (p + 1)`. -/
theorem j0_six_twists_order_sum (c d : ℤ) :
    eisNorm (c - 1) d + eisNorm (c + 1) d +
    eisNorm c (d - 1) + eisNorm c (d + 1) +
    eisNorm (c - 1) (d - 1) + eisNorm (c + 1) (d + 1) =
    6 * (eisNorm c d + 1) := by
  unfold eisNorm
  ring

/-- Second-moment trace conservation across all 6 sextic twists of `j = 0`:
    the traces `{±(2c-d), ±(2d-c), ±(c+d)}` satisfy `∑ t_i^2 = 12 * p`. -/
theorem j0_six_twists_trace_sq_sum (c d : ℤ) :
    (2 * c - d) ^ 2 + (-(2 * c - d)) ^ 2 +
    (2 * d - c) ^ 2 + (-(2 * d - c)) ^ 2 +
    (c + d) ^ 2 + (-(c + d)) ^ 2 =
    12 * eisNorm c d := by
  unfold eisNorm
  ring

end B01C_2
