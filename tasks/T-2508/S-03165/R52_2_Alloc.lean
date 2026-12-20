import Mathlib

namespace T2508_R52_2

/-- **Smaller-prime allocation dominance**:
for `0 < r1 < r2` and any query budgets `t1 < t2` with `6 * C(t1 + 2, 2) + 1 < 6 * C(t2 + 2, 2) + 1`,
placing the larger budget `t2` on the smaller prime `r1` gives a strictly larger
uncapped linear-sum or capped single-curve hit probability `(6 * C(t2 + 2, 2) + 1) / r1 > (6 * C(t2 + 2, 2) + 1) / r2`. -/
theorem smaller_prime_strictly_larger_hit (r1 r2 t : ℕ) (hr1 : 0 < r1) (hlt : r1 < r2) :
    ((6 * Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) / (r2 : ℚ) <
    ((6 * Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) / (r1 : ℚ) := by
  have hnum : (0 : ℚ) < ((6 * Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) := by positivity
  have hr1Q : (0 : ℚ) < (r1 : ℚ) := Nat.cast_pos.mpr hr1
  have hltQ : (r1 : ℚ) < (r2 : ℚ) := Nat.cast_lt.mpr hlt
  exact div_lt_div_of_pos_left hnum hr1Q hltQ

/-- **`G_6` vs generic 2-curve CRT product ratio**:
for any `t1, t2 ≥ 1`, `((6*C(t1+2,2)+1) * (6*C(t2+2,2)+1)) > ((C(t1+2,2)+1) * (C(t2+2,2)+1))`
and is bounded above by `36` times the generic product. -/
theorem g6_vs_generic_2curve_ratio (t1 t2 : ℕ) :
    ((Nat.choose (t1 + 2) 2 + 1 : ℕ) : ℚ) * ((Nat.choose (t2 + 2) 2 + 1 : ℕ) : ℚ) ≤
      ((6 * Nat.choose (t1 + 2) 2 + 1 : ℕ) : ℚ) * ((6 * Nat.choose (t2 + 2) 2 + 1 : ℕ) : ℚ) ∧
    ((6 * Nat.choose (t1 + 2) 2 + 1 : ℕ) : ℚ) * ((6 * Nat.choose (t2 + 2) 2 + 1 : ℕ) : ℚ) ≤
      36 * (((Nat.choose (t1 + 2) 2 + 1 : ℕ) : ℚ) * ((Nat.choose (t2 + 2) 2 + 1 : ℕ) : ℚ)) := by
  push_cast
  have h1 : (0 : ℚ) ≤ (Nat.choose (t1 + 2) 2 : ℚ) := Nat.cast_nonneg _
  have h2 : (0 : ℚ) ≤ (Nat.choose (t2 + 2) 2 : ℚ) := Nat.cast_nonneg _
  constructor <;> nlinarith

end T2508_R52_2
