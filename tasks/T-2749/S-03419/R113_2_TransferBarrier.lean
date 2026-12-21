import Mathlib

namespace R113_2_TransferBarrier

/-- Exponential blowup of MOV target field `F_{p^k}`: for `2 ≤ p` and `B ≤ k`, `2^B ≤ p^k`. -/
theorem mov_target_field_exp_blowup (p k B : ℕ) (hp : 2 ≤ p) (hk : B ≤ k) :
    2 ^ B ≤ p ^ k := by
  calc 2 ^ B ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    _ ≤ p ^ k := Nat.pow_le_pow_left hp k

/-- Bit-length scaling of `F_{p^k}`: if `2^b ≤ p`, then `2^(b * k) ≤ p^k`. -/
theorem extension_field_bit_scaling (p b k : ℕ) (hb : 2 ^ b ≤ p) :
    2 ^ (b * k) ≤ p ^ k := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hb k

/-- Non-supersingular exclusion: if `r > 2` is prime and `r ∣ p + 1` fails, then `k ≠ 2`
when `r` does not divide `p - 1` either (since `p^2 - 1 = (p - 1)(p + 1)`). -/
theorem k_gt_two_iff_not_div_pm_one (p r : ℕ) [Fact r.Prime]
    (h1 : (p : ZMod r) ≠ 1) (h2 : (p : ZMod r) ≠ -1) :
    (p : ZMod r) ^ 2 ≠ 1 := by
  intro hsq
  have hfac : ((p : ZMod r) - 1) * ((p : ZMod r) + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with hm | hp
  · exact h1 (sub_eq_zero.mp hm)
  · exact h2 (eq_neg_of_add_eq_zero_left hp)

end R113_2_TransferBarrier
