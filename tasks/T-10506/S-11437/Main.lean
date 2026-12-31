import Mathlib

namespace ECDLP.R1106

/-- Multi-guess amplification barrier (ECDLP.R1106.H3).

For any natural numbers `q` (group queries), `M` (output candidate guesses),
and `r` (prime subgroup order), if `q * (q - 1) + 2 * M ≥ r`, then with
total work `W = q + M` we have `W * (W + 1) ≥ r` and
`(2 * W + 1)^2 ≥ 4 * r + 1`. -/
theorem H3 (q M r : ℕ) (h : q * (q - 1) + 2 * M ≥ r) :
    (q + M) * (q + M + 1) ≥ r ∧ (2 * (q + M) + 1) ^ 2 ≥ 4 * r + 1 := by
  have hqsub : q - 1 ≤ q := Nat.sub_le q 1
  have hqq : q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q hqsub
  have hexpand : (q + M) * (q + M + 1) =
      q * q + 2 * q * M + M * M + q + M := by ring
  have hstep : q * (q - 1) + 2 * M ≤ (q + M) * (q + M + 1) := by
    rw [hexpand]
    nlinarith [hqq, Nat.zero_le q, Nat.zero_le M]
  have hW : (q + M) * (q + M + 1) ≥ r := le_trans h hstep
  have hsquare : (2 * (q + M) + 1) ^ 2 = 4 * ((q + M) * (q + M + 1)) + 1 := by ring
  constructor
  · exact hW
  · rw [hsquare]
    have hmul : 4 * r ≤ 4 * ((q + M) * (q + M + 1)) :=
      Nat.mul_le_mul_left 4 hW
    omega

/-- Combined form of the multi-guess amplification barrier. -/
theorem main (q M r : ℕ) (h : q * (q - 1) + 2 * M ≥ r) :
    (q + M) * (q + M + 1) ≥ r ∧ (2 * (q + M) + 1) ^ 2 ≥ 4 * r + 1 :=
  H3 q M r h

end ECDLP.R1106
