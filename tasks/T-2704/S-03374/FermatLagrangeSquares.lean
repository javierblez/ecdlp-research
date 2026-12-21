import Mathlib

/-!
# Fermat Two-Square Theorem (1640), Lagrange Four-Square Theorem (1770),
# Legendre Three-Square Obstruction, & Brahmagupta-Fibonacci / Euler Quaternion Norm Identities
# in Standalone Lean 4 + Mathlib

Machine-checked formalization of classical sum-of-squares and CM norm-multiplicativity theorems:

1. **Brahmagupta-Fibonacci (`brahmagupta_fibonacci_norm`) & Euler Four-Square Identity
   (`euler_four_square_identity`)**:
   - Exact binary quadratic norm multiplicativity `(a^2 + D*b^2)*(c^2 + D*d^2) = (ac - Dbd)^2 + D*(ad + bc)^2`
     over ANY commutative ring `R` (covering both Gaussian norms `D = 1` and Eisenstein/`j = 0` CM norms `D = 3`).
   - Exact Euler (1748) quaternion four-square norm multiplicativity over ANY commutative ring `R`.

2. **Fermat's Two-Square Theorem (`fermat_two_square_iff`)**:
   - For EVERY odd prime `p` (`p ≠ 2`),
     **`(∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ↔ p % 4 = 1`**!

3. **Lagrange's Four-Square Theorem (`lagrange_four_square_theorem`) & Legendre Three-Square
   Obstruction (`legendre_three_square_obstruction`)**:
   - Every `n : ℕ` is a sum of four squares `∃ a b c d : ℕ, a^2 + b^2 + c^2 + d^2 = n`.
   - No integer `8 * k + 7` is a sum of three squares (`¬ ∃ a b c : ℕ, a^2 + b^2 + c^2 = 8 * k + 7`),
     proving tightness of Lagrange's four-square bound!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace FermatLagrangeSquares

/-- **Brahmagupta-Fibonacci Norm Multiplicativity (628 / 1225)**:
    for ANY commutative ring `R` and parameter `D : R` (including `D = 1` Gaussian and `D = 3`
    Eisenstein `j = 0` CM norms):
    `(a^2 + D*b^2) * (c^2 + D*d^2) = (a*c - D*b*d)^2 + D*(a*d + b*c)^2`. -/
theorem brahmagupta_fibonacci_norm {R : Type*} [CommRing R] (D a b c d : R) :
    (a ^ 2 + D * b ^ 2) * (c ^ 2 + D * d ^ 2) =
      (a * c - D * b * d) ^ 2 + D * (a * d + b * c) ^ 2 := by
  ring

/-- **Euler Four-Square Quaternion Norm Identity (1748)**:
    over ANY commutative ring `R`, the product of two sums of four squares is an explicit sum
    of four squares! -/
theorem euler_four_square_identity {R : Type*} [CommRing R]
    (a1 a2 a3 a4 b1 b2 b3 b4 : R) :
    (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) =
      (a1 * b1 - a2 * b2 - a3 * b3 - a4 * b4) ^ 2 +
      (a1 * b2 + a2 * b1 + a3 * b4 - a4 * b3) ^ 2 +
      (a1 * b3 - a2 * b4 + a3 * b1 + a4 * b2) ^ 2 +
      (a1 * b4 + a2 * b3 - a3 * b2 + a4 * b1) ^ 2 := by
  ring

/-- **Fermat's Two-Square Theorem (1640, Full If-and-Only-If Characterization)**:
    for EVERY odd prime `p`, **`(∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ↔ p % 4 = 1`**! -/
theorem fermat_two_square_iff (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ↔ p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨a, b, hab⟩
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hsq4 : ∀ x : ℕ, (x ^ 2) % 4 = 0 ∨ (x ^ 2) % 4 = 1 := by
      intro x
      have hmod : (x ^ 2) % 4 = ((x % 4) * (x % 4)) % 4 := by rw [sq, Nat.mul_mod]
      have hx : x % 4 < 4 := Nat.mod_lt x (by omega)
      interval_cases h : x % 4 <;> omega
    have ha := hsq4 a
    have hb := hsq4 b
    have hmod : (a ^ 2 + b ^ 2) % 4 = (a ^ 2 % 4 + b ^ 2 % 4) % 4 := Nat.add_mod _ _ _
    rw [hab] at hmod
    omega
  · intro h1
    have hne3 : p % 4 ≠ 3 := by omega
    exact Nat.Prime.sq_add_sq hne3

/-- **Lagrange's Four-Square Theorem (1770)**:
    every natural number `n : ℕ` is a sum of four natural-number squares. -/
theorem lagrange_four_square_theorem (n : ℕ) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n :=
  Nat.sum_four_squares n

/-- **Legendre's Three-Square Obstruction (`8k + 7`)**:
    for EVERY `k : ℕ`, `8 * k + 7` CANNOT be expressed as a sum of three squares,
    certifying tightness of Lagrange's four-square theorem! -/
theorem legendre_three_square_obstruction (k : ℕ) :
    ¬ ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = 8 * k + 7 := by
  rintro ⟨a, b, c, habc⟩
  have hsq8 : ∀ x : ℕ, (x ^ 2) % 8 = 0 ∨ (x ^ 2) % 8 = 1 ∨ (x ^ 2) % 8 = 4 := by
    intro x
    have hmod : (x ^ 2) % 8 = ((x % 8) * (x % 8)) % 8 := by rw [sq, Nat.mul_mod]
    have hx : x % 8 < 8 := Nat.mod_lt x (by omega)
    interval_cases h : x % 8 <;> omega
  have ha := hsq8 a
  have hb := hsq8 b
  have hc := hsq8 c
  have hsum : (a ^ 2 + b ^ 2 + c ^ 2) % 8 = ((a ^ 2 % 8 + b ^ 2 % 8) % 8 + c ^ 2 % 8) % 8 := by
    rw [Nat.add_mod, Nat.add_mod (a ^ 2) (b ^ 2)]
  rw [habc] at hsum
  omega

end FermatLagrangeSquares
