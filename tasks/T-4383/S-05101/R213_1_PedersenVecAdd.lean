import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace R213_1

/-- Additive homomorphism of 2-element Pedersen vector commitments over any AddCommGroup. -/
theorem pedersen_vec_add {G : Type*} [AddCommGroup G] (G1 G2 H0 : G) (m1 m2 r m1' m2' r' : ℤ) :
    (m1 • G1 + m2 • G2 + r • H0) + (m1' • G1 + m2' • G2 + r' • H0) =
    (m1 + m1') • G1 + (m2 + m2') • G2 + (r + r') • H0 := by
  simp only [add_zsmul]
  abel

end R213_1
