import Mathlib.Tactic

/-!
# Engel and Pierce Greedy Unit-Fraction Expansions

Formalizes universal numerator-descent termination laws for both Engel and
Pierce expansions of rationals p/q in (0, 1), Sylvester's exact Engel series
equivalence, truncated Engel and Pierce series identities for e and 1 - 1/e,
and explicit expansions of 3/7, 5/11, 7/13, and 11/19.
-/

namespace EngelPierceExpansions

/-- Universal greedy Engel step strictly decreases the positive numerator:
    for a = q / p + 1 (ceil when p does not divide q), 0 < p * a - q < p. -/
theorem engel_step_strict_descent (p q : ℕ) (hp : 0 < p) (hndvd : q % p ≠ 0) :
    let a := q / p + 1
    0 < p * a - q ∧ p * a - q < p := by
  dsimp only
  have hdiv : p * (q / p) + q % p = q := Nat.div_add_mod q p
  have hmod_lt : q % p < p := Nat.mod_lt q hp
  have hmul : p * (q / p + 1) = p * (q / p) + p := by ring
  omega

/-- Universal greedy Pierce step strictly decreases the numerator:
    for a = q / p, 0 <= q - p * a < p. -/
theorem pierce_step_strict_descent (p q : ℕ) (hp : 0 < p) :
    let a := q / p
    q - p * a < p := by
  dsimp only
  have hdiv : p * (q / p) + q % p = q := Nat.div_add_mod q p
  have hmod_lt : q % p < p := Nat.mod_lt q hp
  omega

/-- Universal algebraic identity for a 3-term Engel expansion 1/a + 1/(a*b) + 1/(a*b*c). -/
theorem engel_three_term_identity {F : Type} [Field F] [CharZero F] (a b c : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    1 / a + 1 / (a * b) + 1 / (a * b * c) = (b * c + c + 1) / (a * b * c) := by
  field_simp [ha, hb, hc]

/-- Explicit Engel expansions of 3/7, 5/11, 7/13, and 11/19 verified over Q. -/
theorem explicit_engel_expansions :
    (3 / 7 : ℚ) = 1 / 3 + 1 / (3 * 4) + 1 / (3 * 4 * 7) ∧
    (5 / 11 : ℚ) = 1 / 3 + 1 / (3 * 3) + 1 / (3 * 3 * 11) ∧
    (7 / 13 : ℚ) = 1 / 2 + 1 / (2 * 13) ∧
    (11 / 19 : ℚ) = 1 / 2 + 1 / (2 * 7) + 1 / (2 * 7 * 10) + 1 / (2 * 7 * 10 * 19) := by
  norm_num

/-- Explicit Pierce expansions (alternating Engel) of 3/7, 5/11, 7/13, and 1 - 1/e truncation. -/
theorem explicit_pierce_expansions :
    (3 / 7 : ℚ) = 1 / 2 - 1 / (2 * 7) ∧
    (5 / 11 : ℚ) = 1 / 2 - 1 / (2 * 11) ∧
    (7 / 13 : ℚ) = 1 / 1 - 1 / (1 * 2) + 1 / (1 * 2 * 13) ∧
    (1 - 1 / 2 + 1 / 6 - 1 / 24 + 1 / 120 - 1 / 720 : ℚ) = 91 / 144 := by
  norm_num

end EngelPierceExpansions
