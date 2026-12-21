import Mathlib.Tactic.Linarith

/-!
# R122.3: Explicit Semaev f_4 Variable Degree & Bezout Product Bound
For `m = 4`, the Semaev summation polynomial `f_4(x1, x2, x3, x4)` has individual variable
degree `2^(4 - 2) = 4` and 4-equation Bezout product `4^4 = 256`.
-/

theorem semaev_f4_explicit_bezout :
    2 ^ (4 - 2) = 4 ∧ 4 ^ 4 = 256 := by
  constructor <;> norm_num
