import Mathlib.Tactic.Linarith

/-!
# R160.3: Barrett 2-Subtraction Residual Bound x - q * m < 3 * m
Over `ℤ`, if `0 < m`, `0 < B`, `0 <= x < B`, `B - m < mu * m`, and
`q = x * mu / B`, then `x - q * m < 3 * m`.
-/

theorem barrett_two_sub_bound (x m B mu q : ℤ)
    (hm : 0 < m) (hB : 0 < B) (hx : 0 ≤ x) (hxB : x < B)
    (hgt : B - m < mu * m) (hq : q = x * mu / B) :
    x - q * m < 3 * m := by
  have hmod : (x * mu) % B < B := Int.emod_lt_of_pos (x * mu) hB
  have hdef : (x * mu) % B = x * mu - B * (x * mu / B) := Int.emod_def (x * mu) B
  have hq1 : x * mu < B * (q + 1) := by rw [hq]; linarith
  have hstep1 : x * (B - m) ≤ x * (mu * m) := by nlinarith
  have hstep2 : x * mu * m < B * (q + 1) * m := by nlinarith
  have hstep3 : x * m < B * m := by nlinarith
  have hstep4 : (x - q * m) * B < 2 * m * B := by nlinarith
  nlinarith
