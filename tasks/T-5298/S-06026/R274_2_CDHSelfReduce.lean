import Mathlib.Tactic

namespace ECDLP.R274

/-- Random self-reducibility of Computational Diffie-Hellman (CDH):
    solving CDH on rerandomized `(A + r•P, B + s•P)` recovers `(a*b) • P`. -/
theorem cdh_self_reduce {G : Type*} [AddCommGroup G]
    (P A B : G) (a b r s : ℤ)
    (hA : A = a • P) (hB : B = b • P) :
    ((a + r) * (b + s)) • P - s • A - r • B - (r * s) • P = (a * b) • P := by
  rw [hA, hB, ← mul_zsmul, ← mul_zsmul]
  have h1 : (a + r) * (b + s) = a * b + s * a + r * b + r * s := by ring
  rw [h1, add_zsmul, add_zsmul, add_zsmul]
  abel

end ECDLP.R274
