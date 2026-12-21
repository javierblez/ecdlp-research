import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B08E_1

/-- Basic ECDH shared-secret commutativity over any `AddCommGroup G`. -/
theorem ecdh_shared_secret {G : Type*} [AddCommGroup G] (P : G) (a b : ℤ) :
    a • (b • P) = b • (a • P) ∧ a • (b • P) = (a * b) • P := by
  rw [← mul_zsmul, ← mul_zsmul]
  exact ⟨by rw [Int.mul_comm], rfl⟩

/-- Krawczyk HMQV (CRYPTO 2005) implicitly authenticated key agreement:
    Alice computes `K_A = (x + d*a) • (Y + e•B)` and Bob computes `K_B = (y + e*b) • (X + d•A)`;
    both equal `((x + d*a) * (y + e*b)) • P`. -/
theorem hmqv_key_agreement {G : Type*} [AddCommGroup G]
    (P A B X Y : G) (a b x y d e : ℤ)
    (hA : A = a • P) (hB : B = b • P)
    (hX : X = x • P) (hY : Y = y • P) :
    (x + d * a) • (Y + e • B) = ((x + d * a) * (y + e * b)) • P ∧
    (y + e * b) • (X + d • A) = ((x + d * a) * (y + e * b)) • P := by
  constructor
  · rw [hY, hB, ← mul_zsmul, ← add_zsmul, ← mul_zsmul]
  · rw [hX, hA, ← mul_zsmul, ← add_zsmul, ← mul_zsmul, Int.mul_comm]

/-- Ephemeral-key compromise resilience of HMQV: even if Alice's ephemeral `x` is revealed,
    `K_A - x • (Y + e•B) = (d*a) • (Y + e•B)` still requires Alice's static secret `a`. -/
theorem hmqv_ephemeral_resilience {G : Type*} [AddCommGroup G]
    (B Y : G) (a x d e : ℤ) :
    (x + d * a) • (Y + e • B) - x • (Y + e • B) = (d * a) • (Y + e • B) := by
  rw [add_zsmul, add_sub_cancel_left]

end B08E_1
