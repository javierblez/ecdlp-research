import Mathlib.Tactic.Ring

namespace R202_j0_1

/-- Single-step pseudo-Mersenne folding identity for p = B - C (secp256k1: B = 2^256, C = 2^32 + 977):
    (h * B + l) - (h * C + l) = h * (B - C), showing h*B + l ≡ h*C + l (mod p). -/
theorem pseudo_mersenne_fold {R : Type*} [CommRing R] (B C h l : R) :
    (h * B + l) - (h * C + l) = h * (B - C) := by
  ring

end R202_j0_1
