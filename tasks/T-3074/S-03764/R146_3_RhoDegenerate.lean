import Mathlib.Tactic.Linarith

/-!
# R146.3: Non-Degenerate Pollard-Rho Denominator Non-Vanishing
Whenever a Pollard-Rho collision has distinct `Q`-coefficients `b2 ≠ b1`,
the extraction denominator `b2 - b1` is strictly nonzero.
-/

theorem rho_nondegenerate_sub_ne_zero (b1 b2 : ℤ) (h : b2 ≠ b1) :
    b2 - b1 ≠ 0 := by
  intro hz
  apply h
  linarith
