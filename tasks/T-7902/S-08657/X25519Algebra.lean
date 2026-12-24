import Mathlib

/-!
# T-7902 companion: RFC 7748 X25519 arithmetic and Curve25519 birational map

Standalone Lean 4 + Mathlib formalization (standard axioms only, no `sorry`,
`native_decide`, `#` commands, or custom syntax) for the algebraic core of the
RFC 7748 X25519 verifier:

1. RFC 7748 `a24 = (A - 2) / 4` projective doubling identities;
2. differential-addition numerator and denominator identities;
3. the integral Curve25519 Montgomery-to-short-Weierstrass map identity;
4. scalar-clamping byte invariants.
-/

namespace X25519Algebra

section MontgomeryArithmetic

variable {R : Type*} [CommRing R]

/-- Numerator square identity for RFC 7748 `xDBL`:
`(X + Z)^2 * (X - Z)^2 = (X^2 - Z^2)^2`. -/
theorem xdbl_rfc_num_identity (X Z : R) :
    (X + Z) ^ 2 * (X - Z) ^ 2 = (X ^ 2 - Z ^ 2) ^ 2 := by
  ring

/-- RFC 7748 `xDBL` with `a24 = (A - 2)/4`:
if `4*a24 = A - 2`, then the projective formulas
`(AA*BB, E*(AA + a24*E))` equal
`((X^2 - Z^2)^2, 4*X*Z*(X^2 + A*X*Z + Z^2))`, where
`AA=(X+Z)^2`, `BB=(X-Z)^2`, `E=AA-BB`. -/
theorem xdbl_rfc_identity (A a24 X Z : R) (ha24 : 4 * a24 = A - 2) :
    let AA := (X + Z) ^ 2
    let BB := (X - Z) ^ 2
    let E := AA - BB
    (AA * BB, E * (AA + a24 * E)) =
      ((X ^ 2 - Z ^ 2) ^ 2, 4 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2)) := by
  dsimp only
  refine Prod.ext (by ring) ?_
  linear_combination 4 * X ^ 2 * Z ^ 2 * ha24

/-- Differential-addition numerator identity:
`((X1-Z1)(X2+Z2) + (X1+Z1)(X2-Z2))^2 = 4*(X1*X2 - Z1*Z2)^2`. -/
theorem xadd_num_identity (X1 Z1 X2 Z2 : R) :
    ((X1 - Z1) * (X2 + Z2) + (X1 + Z1) * (X2 - Z2)) ^ 2 =
      4 * (X1 * X2 - Z1 * Z2) ^ 2 := by
  ring

/-- Differential-addition denominator identity:
`((X1-Z1)(X2+Z2) - (X1+Z1)(X2-Z2))^2 = 4*(X1*Z2 - Z1*X2)^2`. -/
theorem xadd_den_identity (X1 Z1 X2 Z2 : R) :
    ((X1 - Z1) * (X2 + Z2) - (X1 + Z1) * (X2 - Z2)) ^ 2 =
      4 * (X1 * Z2 - Z1 * X2) ^ 2 := by
  ring

/-- Integral Curve25519-to-short-Weierstrass map identity on
`y^2 = x^3 + A x^2 + x`: the map `(x,y) |-> (9x + 3A, 27y)` lands on
`Y^2 = X^3 + 27(3 - A^2) X + 27(2A^3 - 9A)`. -/
theorem weierstrass_map_identity (A x y : R)
    (h : y ^ 2 = x ^ 3 + A * x ^ 2 + x) :
    (27 * y) ^ 2 =
      (9 * x + 3 * A) ^ 3 +
        27 * (3 - A ^ 2) * (9 * x + 3 * A) +
        27 * (2 * A ^ 3 - 9 * A) := by
  linear_combination 729 * h

end MontgomeryArithmetic

section Clamping

/-- Clear the low three bits of a scalar byte: `b & 248` for `b < 256`. -/
def clampLowByte (b : ℕ) : ℕ :=
  (b / 8) * 8

/-- Clear bit 7 and set bit 6 of the final scalar byte:
`(b & 127) | 64 = (b % 64) + 64`. -/
def clampHighByte (b : ℕ) : ℕ :=
  (b % 64) + 64

/-- A low clamped byte is divisible by 8 (its low three bits are clear). -/
theorem clampLowByte_mod8 (b : ℕ) : clampLowByte b % 8 = 0 := by
  dsimp only [clampLowByte]
  rw [Nat.mul_mod_left]

/-- A high clamped byte has bit 6 set and bit 7 clear: it lies in `[64, 128)`. -/
theorem clampHighByte_bounds (b : ℕ) : 64 ≤ clampHighByte b ∧ clampHighByte b < 128 := by
  dsimp only [clampHighByte]
  have h := Nat.mod_lt b (by decide : 0 < 64)
  omega

/-- A high clamped byte preserves the lower six bits of the input byte. -/
theorem clampHighByte_mod64 (b : ℕ) : clampHighByte b % 64 = b % 64 := by
  dsimp only [clampHighByte]
  rw [Nat.add_mod_right, Nat.mod_mod]

end Clamping

end X25519Algebra
