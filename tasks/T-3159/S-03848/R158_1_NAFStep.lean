import Mathlib.Tactic.Ring

/-!
# R158.1: NAF Signed-Digit Even-Quotient Non-Adjacency Carry
For every integer `q`, both odd residue classes `4*q + 3` and `4*q + 1` leave
an even quotient after extracting the NAF digit `±1`, forcing the next digit to be `0`.
-/

theorem naf_signed_carry_identity (q : ℤ) :
    (4 * q + 3 = 2 * (2 * q + 2) + (-1)) ∧ (4 * q + 1 = 2 * (2 * q) + 1) := by
  exact ⟨by ring, by ring⟩
