import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R118.3: Dual-Recipient Zheng EC Signcryption Key Linearity
In any AddCommGroup, broadcasting ephemeral scalar `k` to two recipients `Y_b1, Y_b2`
satisfies `k • (Y_b1 + Y_b2) = k • Y_b1 + k • Y_b2`.
-/

theorem signcrypt_dual_recipient_linearity
    {G : Type*} [AddCommGroup G]
    (Y_b1 Y_b2 : G) (k : ℤ) :
    k • (Y_b1 + Y_b2) = k • Y_b1 + k • Y_b2 :=
  smul_add k Y_b1 Y_b2
