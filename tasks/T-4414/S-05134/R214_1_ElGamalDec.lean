import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace R214_1

/-- Exact EC-ElGamal decryption identity over any AddCommGroup:
    (M + r • (sk • G0)) - sk • (r • G0) = M. -/
theorem elgamal_decrypt {G : Type*} [AddCommGroup G] (G0 M : G) (sk r : ℤ) :
    (M + r • (sk • G0)) - sk • (r • G0) = M := by
  rw [← mul_zsmul, ← mul_zsmul, mul_comm r sk]
  abel

end R214_1
