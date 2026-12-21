import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R128.1: AOS Ring Signature Closing Step
In any AddCommGroup, if `P0 = x0 • G` and `s0 = k - c0 * x0`, then `s0 • G + c0 • P0 = k • G`.
-/

theorem aos_ring_closing_step
    {G : Type*} [AddCommGroup G]
    (gen P0 : G) (x0 k c0 s0 : ℤ)
    (hP0 : P0 = x0 • gen) (hs0 : s0 = k - c0 * x0) :
    s0 • gen + c0 • P0 = k • gen := by
  rw [hs0, hP0, ← mul_zsmul, ← add_zsmul]
  congr 1
  ring
