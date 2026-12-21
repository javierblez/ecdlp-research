import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R213_2

/-- Scalar multiplication linearity of 2-element Pedersen vector commitments
    over any AddCommGroup. -/
theorem pedersen_vec_smul {G : Type*} [AddCommGroup G] (G1 G2 H0 : G) (m1 m2 r a : ℤ) :
    a • (m1 • G1 + m2 • G2 + r • H0) =
    (a * m1) • G1 + (a * m2) • G2 + (a * r) • H0 := by
  simp only [zsmul_add, ← mul_zsmul]

end R213_2
