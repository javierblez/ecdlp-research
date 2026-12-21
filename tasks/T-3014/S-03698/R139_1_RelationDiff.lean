import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R139.1: Index-Calculus Factor-Base Relation Collision Extraction
In any AddCommGroup, if two factor-base relations satisfy `a1 • G + b1 • Q = F` and
`a2 • G + b2 • Q = F` with the same factor-base combination `F`, subtracting yields
`(a1 - a2) • G + (b1 - b2) • Q = 0`.
-/

theorem index_calc_relation_diff
    {G : Type*} [AddCommGroup G]
    (gen Q F : G) (a1 b1 a2 b2 : ℤ)
    (h1 : a1 • gen + b1 • Q = F)
    (h2 : a2 • gen + b2 • Q = F) :
    (a1 - a2) • gen + (b1 - b2) • Q = 0 := by
  have heq : (a1 • gen + b1 • Q) - (a2 • gen + b2 • Q) = 0 := by
    rw [h1, h2, sub_self]
  rw [sub_zsmul, sub_zsmul, ← heq]
  abel
