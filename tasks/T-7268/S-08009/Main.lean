import Mathlib

namespace ECDLP.R346J0

theorem H2 (a1 b1 a2 b2 : ℤ) :
    (a1 ^ 2 + b1 ^ 2) * (a2 ^ 2 + b2 ^ 2) = (a1 * a2 + b1 * b2) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 := by
  ring

end ECDLP.R346J0
