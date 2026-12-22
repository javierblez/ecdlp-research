import Mathlib.Tactic

namespace ECDLP.R298

/-- Exact EC-ElGamal additive homomorphism `(C2 + D2) - x • (C1 + D1) = M1 + M2`. -/
theorem elgamal_hom_add {G : Type*} [AddCommGroup G]
    (G0 Y C1 C2 D1 D2 M1 M2 : G) (x r1 r2 : ℤ)
    (hY : Y = x • G0)
    (hC1 : C1 = r1 • G0) (hC2 : C2 = M1 + r1 • Y)
    (hD1 : D1 = r2 • G0) (hD2 : D2 = M2 + r2 • Y) :
    (C2 + D2) - x • (C1 + D1) = M1 + M2 := by
  subst hY hC1 hC2 hD1 hD2
  rw [smul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm r1 x, mul_comm r2 x]
  abel

end ECDLP.R298
