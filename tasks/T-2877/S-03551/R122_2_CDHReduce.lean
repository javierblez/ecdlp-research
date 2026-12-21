import Mathlib

namespace T0001_R122_2

/-- CDH-from-ECDLP oracle reduction in any `AddCommGroup`:
extracting `a` from `A = a • P` immediately computes the CDH secret `a • B = (a * b) • P`. -/
theorem cdh_from_dlog_oracle {G : Type*} [AddCommGroup G] (P A B : G) (a b : ℤ)
    (_hA : A = a • P) (hB : B = b • P) :
    a • B = (a * b) • P := by
  rw [hB, ← mul_zsmul]

/-- DDH-from-CDH oracle reduction: testing `C = (a * b) • P` reduces to equality with `a • B`. -/
theorem ddh_from_cdh_oracle {G : Type*} [AddCommGroup G] (P B C : G) (a b : ℤ)
    (hB : B = b • P) :
    C = (a * b) • P ↔ C = a • B := by
  rw [hB, ← mul_zsmul]

end T0001_R122_2
