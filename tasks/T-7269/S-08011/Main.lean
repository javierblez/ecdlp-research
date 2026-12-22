import Mathlib

namespace ECDLP.R346J0

theorem H1 (l q r : ℤ) (h : l ^ 2 + l + 1 = q * r) :
    l ^ 3 - 1 = (l - 1) * q * r ∧ (2 * l + 1) ^ 2 + 3 = 4 * q * r := by
  constructor
  · linear_combination (l - 1) * h
  · linear_combination 4 * h

theorem H2 (a1 b1 a2 b2 : ℤ) :
    (a1 ^ 2 + b1 ^ 2) * (a2 ^ 2 + b2 ^ 2) = (a1 * a2 + b1 * b2) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 := by
  ring

theorem H3 (a1 b1 a2 b2 r : ℤ) (h : a1 * b2 - a2 * b1 = r) :
    r ^ 2 ≤ (a1 ^ 2 + b1 ^ 2) * (a2 ^ 2 + b2 ^ 2) := by
  rw [H2, h]
  nlinarith [sq_nonneg (a1 * a2 + b1 * b2)]

theorem main (a1 b1 a2 b2 l q r : ℤ) (hl : l ^ 2 + l + 1 = q * r)
    (hd : a1 * b2 - a2 * b1 = r) :
    (2 * l + 1) ^ 2 + 3 = 4 * q * r ∧ r ^ 2 ≤ (a1 ^ 2 + b1 ^ 2) * (a2 ^ 2 + b2 ^ 2) :=
  ⟨(H1 l q r hl).2, H3 a1 b1 a2 b2 r hd⟩

end ECDLP.R346J0
