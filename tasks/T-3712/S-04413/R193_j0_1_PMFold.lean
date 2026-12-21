import Mathlib.Tactic.Ring

namespace R193_j0_1

/-- Exact pseudo-Mersenne folding identity for p = R - c (e.g., secp256k1 R = 2^256, c = 2^32 + 977):
    (hi * R + lo) - hi * (R - c) = hi * c + lo. -/
theorem pseudo_mersenne_fold (hi lo R c : ℤ) :
    (hi * R + lo) - hi * (R - c) = hi * c + lo := by
  ring

end R193_j0_1
