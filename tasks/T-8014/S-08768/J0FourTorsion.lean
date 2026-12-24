import Mathlib

/-!
# T-8014 companion: j = 0 4-torsion polynomial P_4(b, x) and doubling to 2-torsion

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the 4-torsion
polynomial on `j = 0` curves `E_b : y^2 = x^3 + b`:

`P_4(b, x) = (x^3 + 10 b)^2 - 3 (6 b)^2 = x^6 + 20 b x^3 - 8 b^2`.

1. `j0_p4_complete_square`: the expanded complete-square identity
   `P_4(b, x) = x^6 + 20 b x^3 - 8 b^2`;
2. `j0_doubling_p4_square`: the doubling x-coordinate numerator identity
   `(x^4 - 8 b x)^3 + b (4 (x^3 + b))^3 = P_4(b, x)^2`;
3. `j0_p4_cm_invariance_mod`: CM cube-root invariance
   `P_4(b, ζ x) = P_4(b, x)` whenever `ζ^3 = 1`;
4. `j0_p4_doubling_numerator`: whenever `P_4(b, x) = 0` and `y^2 = x^3 + b`,
   the doubling x-coordinate numerator satisfies
   `(x^4 - 8 b x)^3 = -b (4 y^2)^3`, meaning the doubled point `[2]P` has
   `y([2]P) = 0` (it is an affine 2-torsion point).
-/

namespace J0FourTorsion

section General

variable {F : Type*} [CommRing F]

/-- The `j = 0` 4-torsion x-polynomial
`P_4(b, x) = (x^3 + 10 b)^2 - 3 (6 b)^2`. -/
def p4 (b x : F) : F :=
  (x ^ 3 + 10 * b) ^ 2 - 3 * (6 * b) ^ 2

/-- **Complete-square expansion**:
`P_4(b, x) = x^6 + 20 b x^3 - 8 b^2`. -/
theorem j0_p4_complete_square (b x : F) :
    p4 b x = x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 := by
  dsimp only [p4]
  ring

/-- **Doubling numerator identity**: the doubling x-coordinate numerator
`(x^4 - 8 b x)^3 + b (4 (x^3 + b))^3` equals `P_4(b, x)^2`. -/
theorem j0_doubling_p4_square (b x : F) :
    (x ^ 4 - 8 * b * x) ^ 3 + b * (4 * (x ^ 3 + b)) ^ 3 = (p4 b x) ^ 2 := by
  dsimp only [p4]
  ring

/-- **CM invariance of `P_4`**: `P_4(b, ζ x) = P_4(b, x)` whenever `ζ^3 = 1`. -/
theorem j0_p4_cm_invariance_mod (ζ b x : F) (hζ : ζ ^ 3 = 1) :
    p4 b (ζ * x) = p4 b x := by
  have h3 : (ζ * x) ^ 3 = x ^ 3 := by
    rw [mul_pow, hζ, one_mul]
  dsimp only [p4]
  rw [h3]

end General

section DoublingToTwoTorsion

variable {F : Type*} [CommRing F]

/-- **4-torsion doubles to affine 2-torsion**: if `P_4(b, x) = 0` and
`y^2 = x^3 + b`, then the doubling x-coordinate numerator satisfies
`(x^4 - 8 b x)^3 = -b (4 y^2)^3`.  Since the doubling x-coordinate is
`(x^4 - 8 b x) / (2 y)^2`, its curve RHS is zero and hence `y([2]P) = 0`, so
`[2]P` is an affine 2-torsion point. -/
theorem j0_p4_doubling_numerator (b x y : F)
    (hp4 : p4 b x = 0) (hy : y ^ 2 = x ^ 3 + b) :
    (x ^ 4 - 8 * b * x) ^ 3 = -b * (4 * y ^ 2) ^ 3 := by
  have hsq := j0_doubling_p4_square b x
  rw [hp4] at hsq
  have hzero : (x ^ 4 - 8 * b * x) ^ 3 + b * (4 * (x ^ 3 + b)) ^ 3 = 0 := by
    simpa using hsq
  rw [hy]
  linear_combination hzero

end DoublingToTwoTorsion

section PrimeField

variable {p : ℕ} [Fact p.Prime]

/-- `ZMod p` specialization of CM invariance for `P_4`. -/
theorem j0_p4_cm_invariance_zmod (ζ b x : ZMod p) (hζ : ζ ^ 3 = 1) :
    p4 b (ζ * x) = p4 b x :=
  j0_p4_cm_invariance_mod ζ b x hζ

end PrimeField

end J0FourTorsion
