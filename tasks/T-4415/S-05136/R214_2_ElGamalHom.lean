import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace R214_2

/-- Additive homomorphism of EC-ElGamal ciphertexts over any AddCommGroup. -/
theorem elgamal_hom_add {G : Type*} [AddCommGroup G] (G0 M1 M2 : G) (sk r1 r2 : ℤ) :
    ((M1 + r1 • (sk • G0)) + (M2 + r2 • (sk • G0))) - sk • (r1 • G0 + r2 • G0) = M1 + M2 := by
  rw [zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm r1 sk, mul_comm r2 sk]
  abel

end R214_2
