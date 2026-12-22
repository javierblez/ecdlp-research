import Mathlib.Tactic

namespace ECDLP.R290

/-- Multi-target simultaneous BSGS recovers linear combination `Q1 + Q2 = ((i1 + i2)*m + (j1 + j2)) • P`. -/
theorem bsgs_multi_target {G : Type*} [AddCommGroup G]
    (P Q1 Q2 : G) (i1 i2 m j1 j2 : ℤ)
    (h1 : Q1 - (i1 * m) • P = j1 • P)
    (h2 : Q2 - (i2 * m) • P = j2 • P) :
    Q1 + Q2 = ((i1 + i2) * m + (j1 + j2)) • P := by
  have heq : ((i1 + i2) * m + (j1 + j2)) • P =
      ((i1 * m) • P + j1 • P) + ((i2 * m) • P + j2 • P) := by
    rw [← add_zsmul, ← add_zsmul, ← add_zsmul]
    congr 1; ring
  rw [heq]
  apply sub_eq_zero.mp
  calc Q1 + Q2 - (((i1 * m) • P + j1 • P) + ((i2 * m) • P + j2 • P))
      = (Q1 - (i1 * m) • P - j1 • P) + (Q2 - (i2 * m) • P - j2 • P) := by abel
    _ = 0 + 0 := by rw [sub_eq_zero.mpr h1, sub_eq_zero.mpr h2]
    _ = 0 := add_zero 0

end ECDLP.R290
