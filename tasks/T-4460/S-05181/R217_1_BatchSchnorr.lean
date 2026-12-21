import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R217_1

/-- Randomized batch Schnorr verification completeness over any AddCommGroup. -/
theorem batch_schnorr_complete {G : Type*} [AddCommGroup G] (G0 R1 R2 Y1 Y2 : G)
    (a1 a2 s1 s2 c1 c2 : ℤ)
    (h1 : s1 • G0 = R1 + c1 • Y1) (h2 : s2 • G0 = R2 + c2 • Y2) :
    (a1 * s1 + a2 * s2) • G0 = (a1 • R1 + a2 • R2) + ((a1 * c1) • Y1 + (a2 * c2) • Y2) := by
  rw [add_zsmul, mul_zsmul, mul_zsmul, h1, h2]
  simp only [zsmul_add, ← mul_zsmul]
  abel

end R217_1
