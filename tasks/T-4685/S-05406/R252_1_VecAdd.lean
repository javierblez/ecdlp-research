import Mathlib.Tactic

namespace PedersenVecAdd

theorem pedersen_vec_add {G : Type*} [AddCommGroup G]
    (a1 a2 r1 b1 b2 r2 : ℤ) (G1 G2 H0 : G) :
    (a1 • G1 + a2 • G2 + r1 • H0) + (b1 • G1 + b2 • G2 + r2 • H0) =
    (a1 + b1) • G1 + (a2 + b2) • G2 + (r1 + r2) • H0 := by
  rw [add_zsmul, add_zsmul, add_zsmul]
  abel

end PedersenVecAdd
