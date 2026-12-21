import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace R212_3

/-- Batched RFC 9497 OPRF linear combination homomorphism over any AddCommGroup:
    k • (c1 • M1 + c2 • M2) = c1 • (k • M1) + c2 • (k • M2). -/
theorem oprf_batch_linear {G : Type*} [AddCommGroup G] (M1 M2 : G) (k c1 c2 : ℤ) :
    k • (c1 • M1 + c2 • M2) = c1 • (k • M1) + c2 • (k • M2) := by
  rw [zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm k c1, mul_comm k c2]

end R212_3
