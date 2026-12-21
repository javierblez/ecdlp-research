import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace R203_1

/-- Elliptic Curve ElGamal decryption exactness: for Y = x•G0 and ciphertext (k•G0, M + k•Y),
    subtracting x•(k•G0) recovers M unconditionally. -/
theorem elgamal_ec_decrypt_exact {G : Type*} [AddCommGroup G] (G0 M : G) (x k : ℤ) :
    (M + k • (x • G0)) - x • (k • G0) = M := by
  have hcomm : k • (x • G0) = x • (k • G0) := by
    rw [← mul_zsmul, ← mul_zsmul, mul_comm]
  rw [hcomm]
  abel

end R203_1
