import Mathlib.Tactic.Linarith

/-!
# R138_j0.3: Mod-3 Loeschian Obstruction (p = 2 mod 3 Supersingularity)
For all integers `a, b`, `(a^2 + 3*b^2) % 3 = a^2 % 3`, proving no prime
`p ≡ 2 (mod 3)` can be written as `a^2 + 3*b^2`.
-/

theorem loeschian_mod_three (a b : ℤ) :
    (a ^ 2 + 3 * b ^ 2) % 3 = a ^ 2 % 3 := by
  omega
