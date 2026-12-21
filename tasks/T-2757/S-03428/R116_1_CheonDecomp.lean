import Mathlib

namespace R116_1_CheonDecomp

/-- Cheon first-stage projection in any `CommGroup`:
if `g ^ (d * q) = 1` (e.g. `d * q = r - 1` in `(ZMod r)ˣ`) and `x = g ^ (k0 + d * k1)`,
then `x ^ q = (g ^ q) ^ k0`, isolating `k0 mod d` via a subgroup of order `d`. -/
theorem cheon_stage1_projection {G : Type*} [CommGroup G] (g x : G) (d q k0 k1 : ℕ)
    (hord : g ^ (d * q) = 1) (hx : x = g ^ (k0 + d * k1)) :
    x ^ q = (g ^ q) ^ k0 := by
  rw [hx, pow_add, mul_pow, ← pow_mul, ← pow_mul]
  have h1 : g ^ (d * k1 * q) = (g ^ (d * q)) ^ k1 := by
    rw [← pow_mul]; congr 1; ring
  rw [h1, hord, one_pow, mul_one, ← pow_mul, mul_comm k0 q]

/-- Cheon second-stage recovery: once `k0` is known, `x * (g ^ k0)⁻¹ = (g ^ d) ^ k1`. -/
theorem cheon_stage2_quotient {G : Type*} [CommGroup G] (g x : G) (d k0 k1 : ℕ)
    (hx : x = g ^ (k0 + d * k1)) :
    x * (g ^ k0)⁻¹ = (g ^ d) ^ k1 := by
  rw [hx, pow_add, mul_comm (g ^ k0), mul_assoc, mul_inv_cancel, mul_one, pow_mul]

end R116_1_CheonDecomp
