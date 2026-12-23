import Mathlib.Tactic

namespace ECDLP.R360J0

/-- Doubled sextic-twist traces from a Cornacchia solution `p = x^2 + 3y^2`:
`[2x, -2x, x+3y, -(x+3y), x-3y, -(x-3y)]`. -/
def cornacchiaTrace (x y : ℤ) : Fin 6 → ℤ :=
  ![2 * x, -(2 * x), x + 3 * y, -(x + 3 * y), x - 3 * y, -(x - 3 * y)]

/-- Actual (undoubled) twist traces as rationals. -/
def cornacchiaTraceQ (x y : ℤ) : Fin 6 → ℚ :=
  fun k => (cornacchiaTrace x y k : ℚ) / 2

/-- Twist orders `p + 1 - t_k` over `ℚ`. -/
def cornacchiaOrder (x y p : ℤ) : Fin 6 → ℚ :=
  fun k => (p : ℚ) + 1 - cornacchiaTraceQ x y k

/-- Cornacchia representation doubles to `4p = (2x)^2 + 3(2y)^2`. -/
theorem cornacchia_doubled_norm (x y : ℤ) :
    4 * (x ^ 2 + 3 * y ^ 2) = (2 * x) ^ 2 + 3 * (2 * y) ^ 2 := by
  ring

/-- Eisenstein norm identity associated with the Cornacchia representation. -/
theorem cornacchia_eisenstein_norm (x y : ℤ) :
    (x + 3 * y) ^ 2 + 3 * (x - y) ^ 2 = 4 * (x ^ 2 + 3 * y ^ 2) := by
  ring

/-- The six Cornacchia sextic-twist traces sum to zero. -/
theorem cornacchia_trace_sum_zero (x y : ℤ) :
    ∑ k : Fin 6, cornacchiaTrace x y k = 0 := by
  simp [Fin.sum_univ_six, cornacchiaTrace]

/-- Sum of squares of the six doubled traces equals `12p` when
`p = x^2 + 3y^2`. -/
theorem cornacchia_trace_sq_sum (x y p : ℤ) (h : p = x ^ 2 + 3 * y ^ 2) :
    ∑ k : Fin 6, (cornacchiaTrace x y k) ^ 2 = 12 * p := by
  simp [Fin.sum_univ_six, cornacchiaTrace]
  nlinarith [h]

/-- Sum of the six twist orders equals `6(p + 1)`. -/
theorem cornacchia_order_sum (x y p : ℤ) :
    ∑ k : Fin 6, cornacchiaOrder x y p k = 6 * ((p : ℚ) + 1) := by
  simp [Fin.sum_univ_six, cornacchiaOrder, cornacchiaTraceQ, cornacchiaTrace]
  ring

/-- Packaged Cornacchia 6-twist support invariants. -/
theorem main (x y p : ℤ) (h : p = x ^ 2 + 3 * y ^ 2) :
    (∑ k : Fin 6, cornacchiaTrace x y k = 0) ∧
    (∑ k : Fin 6, (cornacchiaTrace x y k) ^ 2 = 12 * p) ∧
    (∑ k : Fin 6, cornacchiaOrder x y p k = 6 * ((p : ℚ) + 1)) := by
  exact ⟨cornacchia_trace_sum_zero x y,
    cornacchia_trace_sq_sum x y p h,
    cornacchia_order_sum x y p⟩

end ECDLP.R360J0
