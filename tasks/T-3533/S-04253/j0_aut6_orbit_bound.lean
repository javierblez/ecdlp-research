import Mathlib

/-- If `6 * m ≤ n`, then `m ≤ n`. -/
theorem j0_aut6_orbit_bound (m n : ℕ) (h : 6 * m ≤ n) : m ≤ n := by
  have hm : m ≤ 6 * m := Nat.le_mul_of_pos_left m (by decide : 0 < 6)
  exact le_trans hm h
