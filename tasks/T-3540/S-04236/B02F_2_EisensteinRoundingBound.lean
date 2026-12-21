import Mathlib.Tactic.Linarith

namespace B02F_2

def eisNorm (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

/-- Coordinate-wise Babai rounding box bound in `ℤ[ω]`:
    if `-D ≤ 2a ≤ D` and `-D ≤ 2b ≤ D`, then `4 * N(a + bω) ≤ 3 * D^2` (sharp at `a = D/2, b = -D/2`). -/
theorem eisenstein_babai_box_bound (a b D : ℤ)
    (ha1 : -D ≤ 2 * a) (ha2 : 2 * a ≤ D)
    (hb1 : -D ≤ 2 * b) (hb2 : 2 * b ≤ D) :
    4 * eisNorm a b ≤ 3 * D ^ 2 := by
  unfold eisNorm
  have ha_sq : 4 * a ^ 2 ≤ D ^ 2 := by nlinarith
  have hb_sq : 4 * b ^ 2 ≤ D ^ 2 := by nlinarith
  have hab : -(D ^ 2) ≤ 4 * a * b := by nlinarith
  linarith

/-- Hexagonal-Voronoi rounding bound in `ℤ[ω]`: adding the single constraint `|2*(a - b)| ≤ D`
    cuts the worst-case Eisenstein norm by an exact factor of 3 (`4 * N(a + bω) ≤ D^2`). -/
theorem eisenstein_voronoi_bound (a b D : ℤ)
    (ha1 : -D ≤ 2 * a) (ha2 : 2 * a ≤ D)
    (hb1 : -D ≤ 2 * b) (hb2 : 2 * b ≤ D)
    (hd1 : -D ≤ 2 * (a - b)) (hd2 : 2 * (a - b) ≤ D) :
    4 * eisNorm a b ≤ D ^ 2 := by
  unfold eisNorm
  have ha_sq : 4 * a ^ 2 ≤ D ^ 2 := by nlinarith
  have hb_sq : 4 * b ^ 2 ≤ D ^ 2 := by nlinarith
  have hd_sq : 4 * (a - b) ^ 2 ≤ D ^ 2 := by nlinarith
  by_cases ha0 : 0 ≤ a
  · by_cases hb0 : 0 ≤ b
    · -- Both non-negative: `a^2 - ab + b^2 ≤ max(a^2, b^2)`
      by_cases hab : b ≤ a
      · nlinarith
      · nlinarith
    · -- `a ≥ 0`, `b < 0`: `a^2 - ab + b^2 = (a - b)^2 + a*b ≤ (a - b)^2`
      nlinarith
  · by_cases hb0 : 0 ≤ b
    · -- `a < 0`, `b ≥ 0`: `a^2 - ab + b^2 = (a - b)^2 + a*b ≤ (a - b)^2`
      nlinarith
    · -- Both negative
      by_cases hab : b ≤ a
      · nlinarith
      · nlinarith

end B02F_2
