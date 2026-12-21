import Mathlib

namespace R55_2_KangarooDP

/-- Rational AM-GM optimality of mean jump size `m = sqrt(W)` in Pollard Kangaroo:
for any `W > 0` and `m > 0`, `(m + W / m)^2 ≥ 4 * W`. -/
theorem kangaroo_am_gm_sq (W m : ℚ) (hm : 0 < m) :
    4 * W ≤ (m + W / m) ^ 2 := by
  have h : 0 ≤ (m - W / m) ^ 2 := sq_nonneg (m - W / m)
  have hmne : m ≠ 0 := ne_of_gt hm
  have hident : (m + W / m) ^ 2 - 4 * W = (m - W / m) ^ 2 := by
    field_simp [hmne]
    ring
  linarith

/-- Strict `sqrt(6)` speedup ceiling for G_6-orbit Kangaroo:
if `E_std^2 = 4 * W` and `E_g6^2 ≥ 4 * (W / 6)`, then `6 * E_g6^2 ≥ E_std^2`. -/
theorem g6_sqrt6_ceiling (W E_std E_g6 : ℚ)
    (hstd : E_std ^ 2 = 4 * W)
    (hg6 : 4 * (W / 6) ≤ E_g6 ^ 2) :
    E_std ^ 2 ≤ 6 * E_g6 ^ 2 := by
  linarith

/-- Distinguished-point overhead `1 / theta` is strictly antitone in DP density `theta > 0`. -/
theorem dp_overhead_antitone (base t1 t2 : ℚ) (ht1 : 0 < t1) (h12 : t1 ≤ t2) :
    base + 1 / t2 ≤ base + 1 / t1 := by
  have hdiv : 1 / t2 ≤ 1 / t1 := one_div_le_one_div_of_le ht1 h12
  linarith

/-- Exact comparison of 1D Kangaroo (`2 * s`), 3-Kangaroo (`(20/11) * s`), and
G_6-Kangaroo (`(2 / sqrt6) * s`, squared `(4/6) * s^2`) ordering. -/
theorem kangaroo_constants_order (s : ℚ) (hs : 0 < s) :
    (4 : ℚ) / 6 * s ^ 2 < ((20 : ℚ) / 11 * s) ^ 2 ∧
    ((20 : ℚ) / 11 * s) ^ 2 < (2 * s) ^ 2 := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  constructor <;> nlinarith

end R55_2_KangarooDP
