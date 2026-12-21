import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R132.3: HMQV Authenticated Key Agreement Full Symmetry
In any AddCommGroup, given static keys `A = a • G`, `B = b • G` and ephemeral keys
`X = x • G`, `Y = y • G` with binding scalars `d, e`, Alice's and Bob's HMQV session keys match:
`(x + d * a) • (Y + e • B) = (y + e * b) • (X + d • A)`.
-/

theorem hmqv_full_key_agreement_symmetry
    {G : Type*} [AddCommGroup G]
    (gen A B X Y : G) (a b x y d e : ℤ)
    (hA : A = a • gen) (hB : B = b • gen)
    (hX : X = x • gen) (hY : Y = y • gen) :
    (x + d * a) • (Y + e • B) = (y + e * b) • (X + d • A) := by
  rw [hA, hB, hX, hY, ← mul_zsmul, ← mul_zsmul, ← add_zsmul, ← add_zsmul, ← mul_zsmul, ← mul_zsmul]
  congr 1
  ring
