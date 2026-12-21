import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R113.3: Taproot Internal-Key Tweak Uniqueness
In any AddCommGroup, if two Taproot tweaks `t1, t2` applied to the same internal key `P`
produce the same tweaked output key `P + t1 • G = P + t2 • G`, then `t1 • G = t2 • G`
(and if `G` has prime order `r`, `t1 = t2` in `ZMod r`).
-/

theorem taproot_tweak_uniqueness
    {G : Type*} [AddCommGroup G]
    (P gen : G) (t1 t2 : ℤ)
    (heq : P + t1 • gen = P + t2 • gen) :
    t1 • gen = t2 • gen :=
  add_left_cancel heq
