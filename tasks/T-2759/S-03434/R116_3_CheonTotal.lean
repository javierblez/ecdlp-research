import Mathlib

namespace R116_3_CheonTotal

/-- Cheon total-operation accounting: if Stage 1 performs `W1 ≤ C1` group ops and Stage 2
performs `W2 ≤ C2` group ops, total work `W1 + W2 ≤ C1 + C2`. -/
theorem cheon_total_work_bound (W1 W2 C1 C2 : ℕ) (h1 : W1 ≤ C1) (h2 : W2 ≤ C2) :
    W1 + W2 ≤ C1 + C2 :=
  Nat.add_le_add h1 h2

/-- Divisibility product identity: if `d ∣ (r - 1)`, then `d * ((r - 1) / d) = r - 1`. -/
theorem cheon_divisor_factor (r d : ℕ) (hd : d ∣ r - 1) :
    d * ((r - 1) / d) = r - 1 :=
  Nat.mul_div_cancel' hd

end R116_3_CheonTotal
