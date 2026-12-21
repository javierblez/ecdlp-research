import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R131.3: Batch-Linear VOPRF Evaluation Homomorphism
In any AddCommGroup, given two server evaluations `Z1 = k • B1` and `Z2 = k • B2`
with batch scalar `a`, `Z1 + a • Z2 = k • (B1 + a • B2)`.
-/

theorem oprf_batch_linear_eval
    {G : Type*} [AddCommGroup G]
    (B1 B2 Z1 Z2 : G) (k a : ℤ)
    (h1 : Z1 = k • B1) (h2 : Z2 = k • B2) :
    Z1 + a • Z2 = k • (B1 + a • B2) := by
  rw [h1, h2, smul_add, ← mul_zsmul, ← mul_zsmul, mul_comm a k]
