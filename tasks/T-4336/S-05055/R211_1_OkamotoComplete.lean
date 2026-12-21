import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R211_1

/-- Okamoto two-base identification completeness over any AddCommGroup:
    Y = x1•G1 + x2•G2, R = r1•G1 + r2•G2, s1 = r1 + c*x1, s2 = r2 + c*x2
    implies s1•G1 + s2•G2 = R + c•Y. -/
theorem okamoto_complete {G : Type*} [AddCommGroup G] (G1 G2 Y R : G) (x1 x2 r1 r2 c s1 s2 : ℤ)
    (hY : Y = x1 • G1 + x2 • G2) (hR : R = r1 • G1 + r2 • G2)
    (hs1 : s1 = r1 + c * x1) (hs2 : s2 = r2 + c * x2) :
    s1 • G1 + s2 • G2 = R + c • Y := by
  rw [hs1, hs2, hR, hY]
  simp only [add_zsmul, mul_zsmul, zsmul_add]
  abel

end R211_1
