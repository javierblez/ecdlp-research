import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Ring

/-!
# R173.1: Prime-Power Pohlig-Hellman Digit-0 Isolation
In any `AddCommGroup G`, if `Q = (k0 + q * k1) • P` and `(q^2) • P = 0`, then
`q • Q = k0 • (q • P)`.
-/

theorem pohlig_prime_power_digit0 {G : Type*} [AddCommGroup G] (P Q : G) (q k0 k1 : ℤ)
    (hQ : Q = (k0 + q * k1) • P) (hord : (q ^ 2) • P = 0) :
    q • Q = k0 • (q • P) := by
  calc q • Q = q • ((k0 + q * k1) • P) := by rw [hQ]
    _ = (q * (k0 + q * k1)) • P := (mul_zsmul P q (k0 + q * k1)).symm
    _ = (k0 * q + k1 * q ^ 2) • P := by congr 1; ring
    _ = (k0 * q) • P + (k1 * q ^ 2) • P := add_zsmul P (k0 * q) (k1 * q ^ 2)
    _ = k0 • (q • P) + k1 • ((q ^ 2) • P) := by rw [mul_zsmul, mul_zsmul]
    _ = k0 • (q • P) + k1 • 0 := by rw [hord]
    _ = k0 • (q • P) := by rw [zsmul_zero, add_zero]
