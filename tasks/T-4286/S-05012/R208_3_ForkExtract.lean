import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R208_3

/-- Two-transcript Schnorr forking extraction identity over any AddCommGroup:
    if s1•G0 = R' + c1•Y and s2•G0 = R' + c2•Y, then (s1 - s2)•G0 = (c1 - c2)•Y. -/
theorem blind_schnorr_fork_extract {G : Type*} [AddCommGroup G] (G0 Y R' : G) (s1 s2 c1 c2 : ℤ)
    (h1 : s1 • G0 = R' + c1 • Y) (h2 : s2 • G0 = R' + c2 • Y) :
    (s1 - s2) • G0 = (c1 - c2) • Y := by
  rw [sub_zsmul, sub_zsmul, h1, h2]
  abel

end R208_3
