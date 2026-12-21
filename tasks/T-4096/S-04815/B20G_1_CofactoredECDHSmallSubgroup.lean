import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Ring

namespace B20G_1

/-- Cofactored ECDH (RFC 7748 / NIST SP 800-56A) immunity to Lim-Lee small-subgroup confinement
    attacks over ANY `AddCommGroup G`:
    1. **Small-subgroup annihilation**: if `h • T = 0` (`T ∈ E[h]`), then `(h * sk) • (Q_r + T) = (h * sk) • Q_r`,
       so NO information about `sk mod h` leaks from perturbed public keys `Q_r + T`.
    2. **Shared-secret commutativity**: `(h * a) • (b • P) = (h * b) • (a • P)`.
    3. **Prime-order unscaling**: if `r • Q_r = 0` and `h_inv * h = 1 + k * r`, then
       `h_inv • ((h * sk) • Q_r) = sk • Q_r`! -/
theorem cofactored_ecdh_small_subgroup_immunity {G : Type*} [AddCommGroup G]
    (P Q_r T : G) (h sk a b r h_inv k : ℤ)
    (hT : h • T = 0) (hrQ : r • Q_r = 0) (hinv : h_inv * h = 1 + k * r) :
    ((h * sk) • (Q_r + T) = (h * sk) • Q_r) ∧
    ((h * a) • (b • P) = (h * b) • (a • P)) ∧
    (h_inv • ((h * sk) • Q_r) = sk • Q_r) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [zsmul_add, mul_comm h sk, mul_zsmul, mul_zsmul, hT, zsmul_zero, add_zero, ← mul_zsmul, mul_comm sk h]
  · rw [← mul_zsmul, ← mul_zsmul]
    congr 1; ring
  · rw [← mul_zsmul]
    have hmul : h_inv * (h * sk) = sk + (k * sk) * r := by
      calc h_inv * (h * sk) = (h_inv * h) * sk := by ring
        _ = (1 + k * r) * sk := by rw [hinv]
        _ = sk + (k * sk) * r := by ring
    rw [hmul, add_zsmul, mul_zsmul, hrQ, zsmul_zero, add_zero]

end B20G_1
