import Mathlib

namespace ECDLP.R346J0

theorem H1 (l q r : ℤ) (h : l ^ 2 + l + 1 = q * r) :
    l ^ 3 - 1 = (l - 1) * q * r ∧ (2 * l + 1) ^ 2 + 3 = 4 * q * r := by
  constructor
  · linear_combination (l - 1) * h
  · linear_combination 4 * h

end ECDLP.R346J0
