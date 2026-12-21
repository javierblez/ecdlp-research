import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R114.1: MuSig2 Key Aggregation Consistency
In any AddCommGroup, the aggregated public key `a1 • P1 + a2 • P2` for `P1 = x1 • G`, `P2 = x2 • G`
equals `(a1 * x1 + a2 * x2) • G`.
-/

theorem musig2_key_agg_consistency
    {G : Type*} [AddCommGroup G]
    (gen P1 P2 : G) (x1 x2 a1 a2 : ℤ)
    (hP1 : P1 = x1 • gen) (hP2 : P2 = x2 • gen) :
    a1 • P1 + a2 • P2 = (a1 * x1 + a2 * x2) • gen := by
  rw [hP1, hP2, ← mul_zsmul, ← mul_zsmul, ← add_zsmul]
