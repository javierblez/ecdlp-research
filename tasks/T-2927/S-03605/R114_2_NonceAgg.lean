import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R114.2: MuSig2 Two-Nonce Binding Aggregation
In any AddCommGroup, combining two-nonce commitments `(R11, R12)` and `(R21, R22)`
with binding factor `b` satisfies `(R11 + R21) + b • (R12 + R22) = ((k11 + b * k12) + (k21 + b * k22)) • G`.
-/

theorem musig2_nonce_agg_binding
    {G : Type*} [AddCommGroup G]
    (gen R11 R12 R21 R22 : G) (k11 k12 k21 k22 b : ℤ)
    (h11 : R11 = k11 • gen) (h12 : R12 = k12 • gen)
    (h21 : R21 = k21 • gen) (h22 : R22 = k22 • gen) :
    (R11 + R21) + b • (R12 + R22) = ((k11 + b * k12) + (k21 + b * k22)) • gen := by
  rw [h11, h12, h21, h22, ← add_zsmul, ← add_zsmul, ← mul_zsmul, ← add_zsmul]
  congr 1
  ring
