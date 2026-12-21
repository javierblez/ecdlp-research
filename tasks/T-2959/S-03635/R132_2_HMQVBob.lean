import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R132.2: HMQV Bob Implicit-Signature Session Key
In any AddCommGroup, if `A = a • G` and `X = x • G`, then
`(y + e * b) • (X + d • A) = ((y + e * b) * (x + d * a)) • G`.
-/

theorem hmqv_bob_session_key
    {G : Type*} [AddCommGroup G]
    (gen A X : G) (a b x y d e : ℤ)
    (hA : A = a • gen) (hX : X = x • gen) :
    (y + e * b) • (X + d • A) = ((y + e * b) * (x + d * a)) • gen := by
  rw [hA, hX, ← mul_zsmul, ← add_zsmul, ← mul_zsmul]
