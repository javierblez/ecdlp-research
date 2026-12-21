import Mathlib

namespace R93_1_G6Orbit

/-- Exact `x`-orbit distinctness under `φ(x, y) = (βx, y)` on `j = 0` curves:
for any field `K`, `beta^3 = 1`, `beta ≠ 1`, and `x ≠ 0`, the three x-coordinates
`x`, `beta * x`, `beta^2 * x` are pairwise distinct. -/
theorem g6_x_orbit_distinct {K : Type*} [Field K] (beta x : K)
    (h3 : beta ^ 3 = 1) (hne : beta ≠ 1) (hx : x ≠ 0) :
    x ≠ beta * x ∧ beta * x ≠ beta ^ 2 * x ∧ x ≠ beta ^ 2 * x := by
  have hb_ne0 : beta ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at h3; exact zero_ne_one h3
  have hb2_ne1 : beta ^ 2 ≠ 1 := by
    intro h2
    have : beta = 1 := by
      calc beta = beta * 1 := (mul_one beta).symm
        _ = beta * beta ^ 2 := by rw [h2]
        _ = beta ^ 3 := by ring
        _ = 1 := h3
    exact hne this
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have : (1 - beta) * x = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h2
    · exact hne (eq_of_sub_eq_zero h1).symm
    · exact hx h2
  · intro h
    have : beta * (1 - beta) * x = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · exact hb_ne0 h1a
      · exact hne (eq_of_sub_eq_zero h1b).symm
    · exact hx h2
  · intro h
    have : (1 - beta ^ 2) * x = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h2
    · exact hb2_ne1 (eq_of_sub_eq_zero h1).symm
    · exact hx h2

/-- Negation distinctness: if `2 * y ≠ 0`, then `y ≠ -y`, doubling the 3 x-orbits to 6 distinct points. -/
theorem neg_y_ne_y {K : Type*} [Field K] (y : K) (h2y : 2 * y ≠ 0) :
    y ≠ -y := by
  intro h
  apply h2y
  linear_combination h

end R93_1_G6Orbit
