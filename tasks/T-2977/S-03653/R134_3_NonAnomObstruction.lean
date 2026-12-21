import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R134.3: Non-Anomalous Prime-Order Obstruction to Smart's p-adic Attack
In any AddCommGroup where `r • P = 0` and `p * p_inv = 1 + k * r` (i.e. `gcd(p, r) = 1`,
as holds for every non-anomalous prime-order curve `#E(F_p) = r != p`),
`p_inv • (p • P) = P`, so `p • P = 0 -> P = 0`. Thus `[p]` never maps non-identity points
into the formal-group kernel `E_1(Z/p^2Z)`, obstructing Smart's attack.
-/

theorem smart_non_anomalous_obstruction
    {G : Type*} [AddCommGroup G]
    (P : G) (p p_inv r k : ℤ)
    (hord : r • P = 0)
    (hcoprime : p_inv * p = 1 + k * r) :
    p_inv • (p • P) = P := by
  rw [← mul_zsmul, hcoprime, add_zsmul, one_zsmul, mul_zsmul, hord, smul_zero, add_zero]
