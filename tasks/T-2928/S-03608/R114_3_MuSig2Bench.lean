import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R114.3: 3-Party MuSig2 Key Aggregation Consistency
In any AddCommGroup, aggregating three public keys `P1 = x1 • G`, `P2 = x2 • G`, `P3 = x3 • G`
with rogue-key coefficients `a1, a2, a3` yields `a1 • P1 + a2 • P2 + a3 • P3 = (a1 * x1 + a2 * x2 + a3 * x3) • G`.
-/

theorem musig2_three_party_key_agg
    {G : Type*} [AddCommGroup G]
    (gen P1 P2 P3 : G) (x1 x2 x3 a1 a2 a3 : ℤ)
    (hP1 : P1 = x1 • gen) (hP2 : P2 = x2 • gen) (hP3 : P3 = x3 • gen) :
    a1 • P1 + a2 • P2 + a3 • P3 = (a1 * x1 + a2 * x2 + a3 * x3) • gen := by
  rw [hP1, hP2, hP3, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← add_zsmul, ← add_zsmul]
