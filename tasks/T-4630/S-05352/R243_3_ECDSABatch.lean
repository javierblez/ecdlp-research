import Mathlib.Tactic

namespace ECDSARandBatch

theorem ecdsa_rand_batch_2 {G : Type*} [AddCommGroup G]
    (t s1 s2 z1 z2 r1 r2 : ℤ) (G0 R1 R2 P1 P2 : G)
    (h1 : s1 • R1 = z1 • G0 + r1 • P1)
    (h2 : s2 • R2 = z2 • G0 + r2 • P2) :
    s1 • R1 + (t * s2) • R2 =
    (z1 + t * z2) • G0 + r1 • P1 + (t * r2) • P2 := by
  rw [mul_zsmul, h1, h2, zsmul_add, add_zsmul, mul_zsmul, mul_zsmul]
  abel

end ECDSARandBatch
