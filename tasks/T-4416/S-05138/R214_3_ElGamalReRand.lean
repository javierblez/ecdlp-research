import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace R214_3

/-- EC-ElGamal ciphertext re-randomization preserves the decrypted plaintext M
    over any AddCommGroup. -/
theorem elgamal_rerand_invariant {G : Type*} [AddCommGroup G] (G0 M C1 C2 : G) (sk r' : ℤ)
    (hdec : C2 - sk • C1 = M) :
    (C2 + r' • (sk • G0)) - sk • (C1 + r' • G0) = M := by
  rw [zsmul_add, ← mul_zsmul, ← mul_zsmul, mul_comm r' sk, ← hdec]
  abel

end R214_3
