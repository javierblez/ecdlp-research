import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring

/-!
# R140.1: Uniqueness of Colliding Secret Key per GGM Query Pair
In Shoup's Generic Group Model over a prime-order group `F = ZMod r`, any two linear
queries `a1 + b1 * X` and `a2 + b2 * X` with `b1 ≠ b2` collide for at most ONE secret key `x`.
-/

theorem ggm_distinct_linear_root_unique
    {F : Type*} [Field F] (a1 b1 a2 b2 x y : F)
    (hb : b1 ≠ b2)
    (hx : a1 + b1 * x = a2 + b2 * x)
    (hy : a1 + b1 * y = a2 + b2 * y) :
    x = y := by
  have hdiff : (b1 - b2) * (x - y) = 0 := by
    calc (b1 - b2) * (x - y)
        = ((a1 + b1 * x) - (a2 + b2 * x)) - ((a1 + b1 * y) - (a2 + b2 * y)) := by ring
      _ = ((a2 + b2 * x) - (a2 + b2 * x)) - ((a2 + b2 * y) - (a2 + b2 * y)) := by rw [hx, hy]
      _ = 0 := by ring
  have hne : b1 - b2 ≠ 0 := sub_ne_zero.mpr hb
  have hxy : x - y = 0 := (mul_eq_zero.mp hdiff).resolve_left hne
  exact sub_eq_zero.mp hxy
