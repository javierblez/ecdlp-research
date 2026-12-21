import Mathlib

namespace R112_1_SmartLift

/-- Exact Smart `p`-adic formal-group logarithm extraction on anomalous curves (`#E(F_p) = p`):
if `phiQ = k * phiP` in `ZMod p` (prime `p`) and `phiP ≠ 0`, then `k = phiQ * phiP⁻¹`. -/
theorem smart_padic_extract (p : ℕ) [Fact p.Prime] (phiP phiQ k : ZMod p)
    (hlin : phiQ = k * phiP) (hnz : phiP ≠ 0) :
    k = phiQ * phiP⁻¹ := by
  rw [hlin, mul_assoc, mul_inv_cancel₀ hnz, mul_one]

/-- Additivity of the `p`-adic formal-group quotient `p • P` in `ZMod (p^2)`:
if `u = p * a` and `v = p * b` in `ZMod (p^2)`, then `u * v = 0` (the formal-group
kernel `p*Z_p / p^2*Z_p` has trivial quadratic terms, making `P ↦ -x/y` a homomorphism). -/
theorem formal_group_quadratic_vanish (p : ℕ) (a b : ZMod (p ^ 2)) :
    ((p : ZMod (p ^ 2)) * a) * ((p : ZMod (p ^ 2)) * b) = 0 := by
  have hp2 : ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 0 := by
    have : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) := by
      push_cast; ring
    rw [this, ZMod.natCast_self]
  calc ((p : ZMod (p ^ 2)) * a) * ((p : ZMod (p ^ 2)) * b)
      = ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (a * b) := by ring
    _ = 0 * (a * b) := by rw [hp2]
    _ = 0 := zero_mul _

end R112_1_SmartLift
