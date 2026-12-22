import Mathlib.Tactic

/-!
# Euler Four-Square, Gaussian Norm, Legendre Three-Square, and Tonelli-Shanks

Formalizes the Euler four-square composition identity, Brahmagupta-Fibonacci two-square
identities, Gaussian integer norm multiplicativity, Legendre's mod-8 obstruction to
writing `4^a(8b + 7)` as a sum of three squares, and the Tonelli-Shanks loop invariant.
-/

/-- Euler four-square identity over any commutative ring: the product of two sums
    of four squares is explicitly a sum of four squares. -/
theorem euler_four_square_identity {R : Type} [CommRing R]
    (a1 a2 a3 a4 b1 b2 b3 b4 : R) :
    (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) =
      (a1 * b1 - a2 * b2 - a3 * b3 - a4 * b4) ^ 2 +
      (a1 * b2 + a2 * b1 + a3 * b4 - a4 * b3) ^ 2 +
      (a1 * b3 - a2 * b4 + a3 * b1 + a4 * b2) ^ 2 +
      (a1 * b4 + a2 * b3 - a3 * b2 + a4 * b1) ^ 2 := by
  ring

/-- Brahmagupta-Fibonacci two-square identity in both sign forms, plus exact Gaussian
    integer norm multiplicativity `N((a + bi)(c + di)) = N(a + bi) * N(c + di)`. -/
theorem brahmagupta_fibonacci_gaussian_norm {R : Type} [CommRing R] (a b c d : R) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 ∧
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 := by
  constructor <;> ring

/-- Legendre three-square mod-8 obstruction: no integer of the form `8k + 7` is a sum
    of three integer squares (verified over `ZMod 8` by exhaustion on squares `{0, 1, 4}`). -/
theorem legendre_three_square_mod8_obstruction :
    ∀ a b c : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 ≠ 7 := by
  decide

/-- Tonelli-Shanks modular square-root loop invariant:
    if `r^2 = n * t` and `b = g` is the update factor (`r' = r * b`, `t' = t * b^2`),
    then `(r')^2 = n * t'` is preserved identically, and if `t = 1` then `r^2 = n`. -/
theorem tonelli_shanks_loop_invariant {R : Type} [CommRing R] (n r t b : R)
    (hinv : r ^ 2 = n * t) :
    (r * b) ^ 2 = n * (t * b ^ 2) ∧
    (t = 1 → r ^ 2 = n) := by
  constructor
  · linear_combination b ^ 2 * hinv
  · intro ht; subst ht; simpa using hinv

/-- Legendre three-square `4^a * (8b + 7)` descent step:
    if `x^2 + y^2 + z^2` is divisible by `4`, then `x, y, z` are all even. -/
theorem legendre_three_square_div4_all_even (x y z : ℤ)
    (h : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0) :
    x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0 := by
  have sq_mod4 : ∀ u : ℤ, (u % 2 = 0 → u ^ 2 % 4 = 0) ∧ (u % 2 = 1 → u ^ 2 % 4 = 1) := by
    intro u
    constructor
    · intro h0
      have ⟨k, hk⟩ : ∃ k, u = 2 * k := ⟨u / 2, by omega⟩
      rw [hk, show (2 * k) ^ 2 = 4 * k ^ 2 by ring]; omega
    · intro h1
      have ⟨k, hk⟩ : ∃ k, u = 2 * k + 1 := ⟨u / 2, by omega⟩
      rw [hk, show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring]; omega
  have hx := Int.emod_two_eq_zero_or_one x
  have hy := Int.emod_two_eq_zero_or_one y
  have hz := Int.emod_two_eq_zero_or_one z
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact ⟨hx, hy, hz⟩
  all_goals
    have hxm := (sq_mod4 x).1
    have hxm1 := (sq_mod4 x).2
    have hym := (sq_mod4 y).1
    have hym1 := (sq_mod4 y).2
    have hzm := (sq_mod4 z).1
    have hzm1 := (sq_mod4 z).2
    omega
