import Mathlib

namespace ECDLP.R319

theorem H2 (S M D : ℤ) : 4 * S * M * D ≤ (S + M * D) ^ 2 := by
  nlinarith [sq_nonneg (S - M * D)]

theorem H2_eq (S M D : ℤ) : 4 * S * M * D = (S + M * D) ^ 2 ↔ S = M * D := by
  constructor
  · intro h
    have h0 : (S - M * D) ^ 2 = 0 := by nlinarith [h]
    have h1 : S - M * D = 0 := pow_eq_zero_iff (by norm_num) |>.mp h0
    linarith
  · intro h
    subst h
    ring

end ECDLP.R319
