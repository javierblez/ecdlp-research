import Mathlib.Tactic.Linarith

/-!
# R160.2: Barrett Quotient Non-Overshoot Bound (x * mu) / B <= x / m
Over `ℤ`, if `0 < m`, `0 < B`, `0 <= x`, and `mu * m <= B`, then
`x * mu / B <= x / m`.
-/

theorem barrett_quotient_le_exact (x m B mu : ℤ)
    (hm : 0 < m) (hB : 0 < B) (hx : 0 ≤ x) (hle : mu * m ≤ B) :
    x * mu / B ≤ x / m := by
  have h1 : B * (x * mu / B) ≤ x * mu := by
    have hmodB : 0 ≤ (x * mu) % B := Int.emod_nonneg (x * mu) (by omega)
    have hdefB : (x * mu) % B = x * mu - B * (x * mu / B) := Int.emod_def (x * mu) B
    linarith
  have h2 : x * (mu * m) ≤ x * B := Int.mul_le_mul_of_nonneg_left hle hx
  have h3 : B * (x * mu / B) * m ≤ x * B := by nlinarith
  have h4 : (x * mu / B) * m ≤ x := by nlinarith
  have h5 : x < (x / m + 1) * m := by
    have hmod := Int.emod_lt_of_pos x hm
    have hdef : x % m = x - m * (x / m) := Int.emod_def x m
    nlinarith
  nlinarith
