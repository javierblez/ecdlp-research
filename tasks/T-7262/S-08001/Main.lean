import Mathlib

namespace ECDLP.R319

theorem H1 (W m a : ℤ) : 4 * a * W * m ^ 2 ≤ (W + a * m ^ 2) ^ 2 := by
  nlinarith [sq_nonneg (W - a * m ^ 2)]

theorem H1_eq (W m a : ℤ) : 4 * a * W * m ^ 2 = (W + a * m ^ 2) ^ 2 ↔ W = a * m ^ 2 := by
  constructor
  · intro h
    have h0 : (W - a * m ^ 2) ^ 2 = 0 := by nlinarith [h]
    have h1 : W - a * m ^ 2 = 0 := pow_eq_zero_iff (by norm_num) |>.mp h0
    linarith
  · intro h
    subst h
    ring

end ECDLP.R319
