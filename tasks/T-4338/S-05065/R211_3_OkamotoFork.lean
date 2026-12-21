import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R211_3

/-- Two-transcript forking extraction for Okamoto two-base identification
    over any AddCommGroup. -/
theorem okamoto_fork_extract {G : Type*} [AddCommGroup G] (G1 G2 Y R : G)
    (s1 s2 s1' s2' c c' : ℤ)
    (h1 : s1 • G1 + s2 • G2 = R + c • Y)
    (h2 : s1' • G1 + s2' • G2 = R + c' • Y) :
    (s1 - s1') • G1 + (s2 - s2') • G2 = (c - c') • Y := by
  have h := sub_eq_zero.mpr (congrArg₂ (· - ·) h1 h2)
  apply sub_eq_zero.mp
  rw [sub_zsmul, sub_zsmul, sub_zsmul, ← h]
  abel

end R211_3
