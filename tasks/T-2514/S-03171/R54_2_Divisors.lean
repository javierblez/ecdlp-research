import Mathlib

namespace T2514_R54_2

/-- **Two-stage Cheon AM-GM lower bound (squared rational form)**:
if `A ≥ 0`, `B ≥ 0` represent the two Cheon stage costs with `A^2 = (r - 1) / (6 * d)`
and `B^2 = d`, then `4 * A * B ≤ (A + B)^2`, and squaring gives
`16 * (A^2 * B^2) ≤ (A + B)^4`, i.e., `16 * ((r - 1) / 6) ≤ (A + B)^4`. -/
theorem cheon_two_stage_amgm (A B r_sub_1 d : ℚ)
    (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B) (hd : d ≠ 0)
    (hA : A ^ 2 = r_sub_1 / (6 * d)) (hB : B ^ 2 = d) :
    16 * (r_sub_1 / 6) ≤ (A + B) ^ 4 := by
  have hprod : A ^ 2 * B ^ 2 = r_sub_1 / 6 := by
    rw [hA, hB]
    field_simp [hd]
  have hAB : 0 ≤ A * B := mul_nonneg hA_nn hB_nn
  have hsq : (A + B) ^ 4 - 16 * (A ^ 2 * B ^ 2) =
      ((A - B) ^ 2) * ((A + B) ^ 2 + 4 * A * B) := by ring
  have hnn : 0 ≤ ((A - B) ^ 2) * ((A + B) ^ 2 + 4 * A * B) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (A + B)])
  rw [← hprod]
  linarith

end T2514_R54_2
