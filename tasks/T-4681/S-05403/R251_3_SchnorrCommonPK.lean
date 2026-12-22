import Mathlib.Tactic

namespace SchnorrCommonPK

theorem schnorr_common_pk_batch {G : Type*} [AddCommGroup G]
    (t s1 s2 c1 c2 : ℤ) (G0 R1 R2 P : G)
    (h1 : s1 • G0 = R1 + c1 • P) (h2 : s2 • G0 = R2 + c2 • P) :
    (s1 + t * s2) • G0 = (R1 + t • R2) + (c1 + t * c2) • P := by
  rw [add_zsmul, mul_zsmul, h1, h2, zsmul_add, add_zsmul, mul_zsmul]
  abel

end SchnorrCommonPK
