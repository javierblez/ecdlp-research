import Mathlib.Tactic.Linarith

/-!
# R155.3: Schoof l = 2 Parity Law
Over `ℤ`, if `N = p + 1 - t` and `p % 2 = 1`, then `N % 2 = t % 2`.
-/

theorem schoof_mod2_parity (p t N : ℤ) (hN : N = p + 1 - t) (hp : p % 2 = 1) :
    N % 2 = t % 2 := by
  omega
