import Mathlib.Tactic.Linarith

namespace R192_j0_1

/-- Montgomery REDC numerator upper bound: if T < R*N, m < R, and N > 0,
    then T + m*N < 2*R*N, guaranteeing t = (T + m*N)/R < 2*N. -/
theorem mont_redc_upper_bound (T m R N : ℤ) (hT : T < R * N) (hm : m < R) (hN : 0 < N) :
    T + m * N < 2 * R * N := by
  have hmN : m * N < R * N := mul_lt_mul_of_pos_right hm hN
  linarith

end R192_j0_1
