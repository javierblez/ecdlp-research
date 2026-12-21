import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R128.2: Linkable Ring Signature Key-Image Consistency
In any AddCommGroup, if `I = x0 • H` and `s0 = k - c0 * x0`, then `s0 • H + c0 • I = k • H`.
-/

theorem lsag_key_image_consistency
    {G : Type*} [AddCommGroup G]
    (H I : G) (x0 k c0 s0 : ℤ)
    (hI : I = x0 • H) (hs0 : s0 = k - c0 * x0) :
    s0 • H + c0 • I = k • H := by
  rw [hs0, hI, ← mul_zsmul, ← add_zsmul]
  congr 1
  ring
