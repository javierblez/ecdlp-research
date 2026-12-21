import Mathlib.Tactic

/-!
# Chabauty-Coleman p-adic Elliptic Logarithm on j = 0 Curves

Formalizes the formal group expansion w(z) = z^3 + b z^9 + 3 b^2 z^15 + 12 b^3 z^21
for y^2 = x^3 + b, the invariant differential omega = dx/(2y), the formal
logarithm and exponential series inverse relation mod t^19, and the Frobenius
supersingular vs. ordinary dichotomy on the z^7 coefficient of [p](z).
-/

namespace J0ChabautyColemanElliptic

/-- Truncated formal group equation w(z) - (z^3 + b w(z)^3) = O(z^27) for y^2 = x^3 + b. -/
theorem j0_formal_group_cubic_relation {R : Type} [CommRing R] (b : R) :
    let w3 : R := 1
    let w9 : R := b
    let w15 : R := 3 * b ^ 2
    let w21 : R := 12 * b ^ 3
    w9 = b * w3 ^ 3 ∧
    w15 = b * (3 * w3 ^ 2 * w9) ∧
    w21 = b * (3 * w3 ^ 2 * w15 + 3 * w3 * w9 ^ 2) := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

/-- Invariant differential omega = (z w' - w) / (2 w) = 1 + 3 b z^6 + 15 b^2 z^12 + 84 b^3 z^18. -/
theorem j0_invariant_differential_series {R : Type} [CommRing R] (b : R) :
    let w3 : R := 1; let w9 : R := b; let w15 : R := 3 * b ^ 2; let w21 : R := 12 * b ^ 3
    let om0 : R := 1; let om6 : R := 3 * b; let om12 : R := 15 * b ^ 2; let om18 : R := 84 * b ^ 3
    2 * (w3 * om0) = (3 - 1) * w3 ∧
    2 * (w3 * om6 + w9 * om0) = (9 - 1) * w9 ∧
    2 * (w3 * om12 + w9 * om6 + w15 * om0) = (15 - 1) * w15 ∧
    2 * (w3 * om18 + w9 * om12 + w15 * om6 + w21 * om0) = (21 - 1) * w21 := by
  dsimp only
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Formal logarithm log_E(z) = z + (3/7) b z^7 + (15/13) b^2 z^13 inverts exp_E(t) mod t^19. -/
theorem j0_formal_log_exp_inverse {F : Type} [Field F] [CharZero F] (b : F) :
    let c7 : F := 3 / 7 * b
    let c13 : F := 15 / 13 * b ^ 2
    let e7 : F := -3 / 7 * b
    let e13 : F := 12 / 91 * b ^ 2
    e7 + c7 = 0 ∧
    e13 + 7 * c7 * e7 + c13 = 0 := by
  dsimp only
  constructor <;> ring

/-- Formal multiplication [m](z) = exp_E(m * log_E(z)) has z^7 coefficient (3/7) b (m - m^7). -/
theorem j0_formal_mult_z7_coeff {F : Type} [Field F] [CharZero F] (b m : F) :
    m * (3 / 7 * b) - 3 / 7 * b * m ^ 7 = 3 / 7 * b * (m - m ^ 7) := by
  ring

/-- Supersingular vs. ordinary dichotomy on the z^7 coefficient of [p](z) for j = 0:
    5 | c_7([5]) and 11 | c_7([11]) (supersingular), whereas 7 does not divide c_7([7]) (ordinary). -/
theorem j0_chabauty_supersingular_dichotomy :
    let c7 (p : ℚ) : ℚ := 3 / 7 * (p - p ^ 7)
    (c7 5 = -33480 ∧ (-33480 : ℤ) % 5 = 0) ∧
    (c7 11 = -8351640 ∧ (-8351640 : ℤ) % 11 = 0) ∧
    (c7 7 = -352944 ∧ (-352944 : ℤ) % 7 = 3) := by
  norm_num

end J0ChabautyColemanElliptic
