import Mathlib.Tactic

namespace PedersenVecScale

theorem pedersen_vec_scale {G : Type*} [AddCommGroup G]
    (t a1 a2 r : ℤ) (G1 G2 H0 : G) :
    t • (a1 • G1 + a2 • G2 + r • H0) =
    (t * a1) • G1 + (t * a2) • G2 + (t * r) • H0 := by
  rw [zsmul_add, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]

end PedersenVecScale
