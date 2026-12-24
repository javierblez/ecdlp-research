import Mathlib

/-!
# T-7956 companion: P-256 Jacobian `a = -3` slope factor and mixed addition

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the algebraic core of
the NIST P-256 Jacobian verifier:

1. `p256_a_neg3_doubling_numerator`: the `a = -3` Jacobian doubling numerator
   factorizes as `3 X^2 - 3 Z^4 = 3 (X - Z^2)(X + Z^2)`;
2. `mixed_add_x_affine`: with `Z1 = 1`, the mixed Jacobian-affine addition
   `X3 / Z3^2` equals the affine addition x-coordinate formula
   `((y2 - y1)/(x2 - x1))^2 - x1 - x2`;
3. `mixed_add_y_affine`: the mixed-addition `Y3 / Z3^3` equals the affine
   addition y-coordinate formula `lambda * (x1 - x3) - y1`.
-/

namespace P256Jacobian

section FieldAlgebra

variable {F : Type*} [Field F]

/-- `a = -3` Jacobian doubling numerator factorization. -/
theorem p256_a_neg3_doubling_numerator (X Z : F) :
    3 * X ^ 2 + (-3) * Z ^ 4 = 3 * (X - Z ^ 2) * (X + Z ^ 2) := by
  ring

/-- Mixed-addition `X3` before scaling, for `Z1 = 1`. -/
def mixedAddX (x1 y1 x2 y2 : F) : F :=
  let H := x2 - x1
  let r := y2 - y1
  r ^ 2 - H ^ 3 - 2 * (x1 * H ^ 2)

/-- Mixed-addition `Y3` before scaling, for `Z1 = 1`. -/
def mixedAddY (x1 y1 x2 y2 : F) : F :=
  let H := x2 - x1
  let r := y2 - y1
  let X3 := mixedAddX x1 y1 x2 y2
  r * (x1 * H ^ 2 - X3) - y1 * H ^ 3

/-- Mixed-addition `Z3` for `Z1 = 1` is `x2 - x1`. -/
def mixedAddZ (x1 x2 : F) : F :=
  x2 - x1

/-- Affine x-coordinate of mixed Jacobian-affine addition. -/
theorem mixed_add_x_affine (x1 y1 x2 y2 : F) (hH : x2 - x1 ≠ 0) :
    mixedAddX x1 y1 x2 y2 / mixedAddZ x1 x2 ^ 2 =
      ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2 := by
  dsimp only [mixedAddX, mixedAddZ]
  field_simp [hH]
  ring

/-- Affine y-coordinate of mixed Jacobian-affine addition. -/
theorem mixed_add_y_affine (x1 y1 x2 y2 : F) (hH : x2 - x1 ≠ 0) :
    mixedAddY x1 y1 x2 y2 / mixedAddZ x1 x2 ^ 3 =
      ((y2 - y1) / (x2 - x1)) *
        (x1 - mixedAddX x1 y1 x2 y2 / mixedAddZ x1 x2 ^ 2) - y1 := by
  dsimp only [mixedAddY, mixedAddX, mixedAddZ]
  field_simp [hH]

end FieldAlgebra

end P256Jacobian
