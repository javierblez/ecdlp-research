import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R117.3: Stealth Key Ephemeral Difference Independence
In any AddCommGroup, two stealth public keys `P1 = B + h1 • G` and `P2 = B + h2 • G`
derived for the same spend key `B` satisfy `P1 - P2 = (h1 - h2) • G`, independent of `B`.
-/

theorem stealth_key_diff_independent
    {G : Type*} [AddCommGroup G]
    (gen B P1 P2 : G) (h1 h2 : ℤ)
    (hP1 : P1 = B + h1 • gen) (hP2 : P2 = B + h2 • gen) :
    P1 - P2 = (h1 - h2) • gen := by
  rw [hP1, hP2, sub_zsmul]
  abel
