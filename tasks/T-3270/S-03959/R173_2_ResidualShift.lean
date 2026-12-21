import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

/-!
# R173.2: Prime-Power Pohlig-Hellman Residual Shift for Digit 1
In any `AddCommGroup G`, if `Q = (k0 + q * k1) • P`, then
`Q - k0 • P = k1 • (q • P)`.
-/

theorem pohlig_residual_shift {G : Type*} [AddCommGroup G] (P Q : G) (q k0 k1 : ℤ)
    (hQ : Q = (k0 + q * k1) • P) :
    Q - k0 • P = k1 • (q • P) := by
  have h1 : q * k1 = k1 * q := mul_comm q k1
  rw [hQ, h1, add_zsmul, mul_zsmul]
  abel
