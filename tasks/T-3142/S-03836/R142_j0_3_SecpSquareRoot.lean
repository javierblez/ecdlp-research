import Mathlib.Tactic.Ring

/-!
# R142_j0.3: secp256k1 p = 4*m + 3 Square-Root Exponent Identity
For any prime `p = 4*m + 3`, `p + 1 = 4 * (m + 1)`.
-/

theorem secp256k1_sqrt_exp_identity (m : ℕ) :
    (4 * m + 3) + 1 = 4 * (m + 1) := by
  ring
