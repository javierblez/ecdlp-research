import Mathlib.Tactic.Linarith

/-!
# R136.3: JKSTT Lifting Coefficient-Size Lower Bound
When lifting `r >= 4` points from `E(F_p)` to `Etilde(Q)` over a `b`-bit prime `p`,
the interpolated Weierstrass coefficient / discriminant bit-size `3 * r * b` is at least `12 * b`.
-/

theorem xedni_jkstt_coeff_barrier (r b : ℕ) (hr : 4 ≤ r) :
    12 * b ≤ 3 * r * b := by
  have h1 : 12 ≤ 3 * r := by omega
  exact Nat.mul_le_mul_right b h1
