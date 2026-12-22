import Mathlib.Tactic

namespace PedersenRandBatch

theorem pedersen_rand_batch {G : Type*} [AddCommGroup G]
    (t m1 r1 m2 r2 : ℤ) (G0 H0 : G) :
    t • (m1 • G0 + r1 • H0) + (m2 • G0 + r2 • H0) =
    (t * m1 + m2) • G0 + (t * r1 + r2) • H0 := by
  rw [zsmul_add, ← mul_zsmul, ← mul_zsmul, add_zsmul, add_zsmul]
  abel

end PedersenRandBatch
