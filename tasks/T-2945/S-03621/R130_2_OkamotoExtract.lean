import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R130.2: Okamoto Special-Soundness Difference Linearity
In any AddCommGroup, `(s1 - t1) • G + (s2 - t2) • H = (s1 • G + s2 • H) - (t1 • G + t2 • H)`.
-/

theorem okamoto_difference_linearity
    {G : Type*} [AddCommGroup G]
    (gen H : G) (s1 s2 t1 t2 : ℤ) :
    (s1 - t1) • gen + (s2 - t2) • H = (s1 • gen + s2 • H) - (t1 • gen + t2 • H) := by
  rw [sub_zsmul, sub_zsmul]
  abel
