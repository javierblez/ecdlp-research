import Mathlib.Tactic

namespace SchnorrBatch3

theorem schnorr_rand_batch_3 {G : Type*} [AddCommGroup G]
    (t2 t3 s1 s2 s3 c1 c2 c3 : ℤ) (G0 R1 R2 R3 P1 P2 P3 : G)
    (h1 : s1 • G0 = R1 + c1 • P1)
    (h2 : s2 • G0 = R2 + c2 • P2)
    (h3 : s3 • G0 = R3 + c3 • P3) :
    (s1 + t2 * s2 + t3 * s3) • G0 =
    (R1 + t2 • R2 + t3 • R3) + (c1 • P1 + (t2 * c2) • P2 + (t3 * c3) • P3) := by
  rw [add_zsmul, add_zsmul, mul_zsmul, mul_zsmul, h1, h2, h3]
  rw [zsmul_add, zsmul_add, mul_zsmul, mul_zsmul]
  abel

end SchnorrBatch3
