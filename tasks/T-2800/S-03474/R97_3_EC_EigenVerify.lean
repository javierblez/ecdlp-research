import Mathlib

namespace R97_3_EC_EigenVerify

/-- Exact endomorphism inverse identity: if `lam^2 + lam + 1 = 0` in `ZMod r`, then
`lam * lam^2 = 1`, so `φ⁻¹ = φ²` on `E(F_p)`. -/
theorem endo_inv_eq_sq (r : ℕ) (lam : ZMod r) (h : lam ^ 2 + lam + 1 = 0) :
    lam * lam ^ 2 = 1 := by
  linear_combination (lam - 1) * h

end R97_3_EC_EigenVerify
