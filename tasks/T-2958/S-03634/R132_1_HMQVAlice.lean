import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R132.1: HMQV Alice Implicit-Signature Session Key
In any AddCommGroup, if `B = b • G` and `Y = y • G`, then
`(x + d * a) • (Y + e • B) = ((x + d * a) * (y + e * b)) • G`.
-/

theorem hmqv_alice_session_key
    {G : Type*} [AddCommGroup G]
    (gen B Y : G) (a b x y d e : ℤ)
    (hB : B = b • gen) (hY : Y = y • gen) :
    (x + d * a) • (Y + e • B) = ((x + d * a) * (y + e * b)) • gen := by
  rw [hB, hY, ← mul_zsmul, ← add_zsmul, ← mul_zsmul]
