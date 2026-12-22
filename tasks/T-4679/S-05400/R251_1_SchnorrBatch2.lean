import Mathlib.Tactic

namespace SchnorrBatch2

theorem schnorr_rand_batch_2 {G : Type*} [AddCommGroup G]
    (t s1 s2 c1 c2 : ℤ) (G0 R1 R2 P1 P2 : G)
    (h1 : s1 • G0 = R1 + c1 • P1) (h2 : s2 • G0 = R2 + c2 • P2) :
    (s1 + t * s2) • G0 = (R1 + t • R2) + (c1 • P1 + (t * c2) • P2) := by
  rw [add_zsmul, mul_zsmul, h1, h2, zsmul_add, mul_zsmul]
  abel

end SchnorrBatch2
