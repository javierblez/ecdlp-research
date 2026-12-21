import Mathlib

namespace T0001_R122_1

/-- Elliptic-Curve Diffie-Hellman (ECDH) shared-secret symmetry in any `AddCommGroup`:
`a • (b • P) = b • (a • P)`. -/
theorem ecdh_shared_secret_sym {G : Type*} [AddCommGroup G] (P : G) (a b : ℤ) :
    a • (b • P) = b • (a • P) := by
  rw [← mul_zsmul, ← mul_zsmul, mul_comm]

/-- CDH random self-reducibility blinding identity in any `AddCommGroup`:
scaling `(A, B)` by random `(u, v)` scales the CDH target by `u * v`. -/
theorem cdh_random_self_reducible {G : Type*} [AddCommGroup G] (P : G) (a b u v : ℤ) :
    (u * a) • ((v * b) • P) = (u * v) • (a • (b • P)) := by
  rw [← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
  congr 1
  ring

end T0001_R122_1
