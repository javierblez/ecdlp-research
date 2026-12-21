import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R217_3

/-- Shared-key batch Schnorr aggregation over any AddCommGroup. -/
theorem batch_schnorr_shared_key {G : Type*} [AddCommGroup G] (G0 R1 R2 Y : G)
    (a1 a2 s1 s2 c1 c2 : ℤ)
    (h1 : s1 • G0 = R1 + c1 • Y) (h2 : s2 • G0 = R2 + c2 • Y) :
    (a1 * s1 + a2 * s2) • G0 = (a1 • R1 + a2 • R2) + (a1 * c1 + a2 * c2) • Y := by
  rw [add_zsmul, mul_zsmul, mul_zsmul, h1, h2]
  simp only [add_zsmul, zsmul_add, ← mul_zsmul]
  abel

end R217_3
