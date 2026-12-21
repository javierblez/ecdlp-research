import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs

/-!
# R158.3: Radix-w Windowed Scalar Multiplication Decomposition
Over any `AddCommGroup G`, `(w * q + r) • P = w • (q • P) + r • P`.
-/

theorem window_radix_decomp {G : Type*} [AddCommGroup G]
    (P : G) (w q r : ℤ) :
    (w * q + r) • P = w • (q • P) + r • P := by
  rw [add_zsmul, mul_zsmul]
