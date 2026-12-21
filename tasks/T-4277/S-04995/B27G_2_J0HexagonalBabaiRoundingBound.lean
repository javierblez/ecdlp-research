import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B27G_2

/-- Sharp `j = 0` `A_2` Hexagonal Babai-Rounding Covering-Radius Bound Theorem over `ℤ`:
    for `r = a^2 - a*b + b^2 > 0` and Babai rounding residuals `|2*e1| ≤ r`, `|2*e2| ≤ r`,
    the reduced GLV vector `(k1, k2)` satisfies:
    1. `r * (k1^2 - k1*k2 + k2^2) = e1^2 - e1*e2 + e2^2`.
    2. `4 * (e1^2 - e1*e2 + e2^2) ≤ 3 * r^2`.
    3. `4 * (k1^2 - k1*k2 + k2^2) ≤ 3 * r` (exact hexagonal covering radius `√(3/4 * r)`)! -/
theorem j0_hexagonal_babai_rounding_bound (a b r e1 e2 k1 k2 : ℤ)
    (hr_eq : r = a ^ 2 - a * b + b ^ 2) (hr_pos : 0 < r)
    (hk1 : r * k1 = e1 * a - e2 * b)
    (hk2 : r * k2 = e1 * b + e2 * (a - b))
    (he1_lo : -r ≤ 2 * e1) (he1_hi : 2 * e1 ≤ r)
    (he2_lo : -r ≤ 2 * e2) (he2_hi : 2 * e2 ≤ r) :
    (r * (k1 ^ 2 - k1 * k2 + k2 ^ 2) = e1 ^ 2 - e1 * e2 + e2 ^ 2) ∧
    (4 * (e1 ^ 2 - e1 * e2 + e2 ^ 2) ≤ 3 * r ^ 2) ∧
    (4 * (k1 ^ 2 - k1 * k2 + k2 ^ 2) ≤ 3 * r) := by
  have hnorm_r2 : r * (r * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) = r * (e1 ^ 2 - e1 * e2 + e2 ^ 2) := by
    calc r * (r * (k1 ^ 2 - k1 * k2 + k2 ^ 2))
        = (r * k1) ^ 2 - (r * k1) * (r * k2) + (r * k2) ^ 2 := by ring
      _ = (e1 * a - e2 * b) ^ 2 - (e1 * a - e2 * b) * (e1 * b + e2 * (a - b)) +
          (e1 * b + e2 * (a - b)) ^ 2 := by rw [hk1, hk2]
      _ = (a ^ 2 - a * b + b ^ 2) * (e1 ^ 2 - e1 * e2 + e2 ^ 2) := by ring
      _ = r * (e1 ^ 2 - e1 * e2 + e2 ^ 2) := by rw [← hr_eq]
  have hnorm : r * (k1 ^ 2 - k1 * k2 + k2 ^ 2) = e1 ^ 2 - e1 * e2 + e2 ^ 2 :=
    mul_left_cancel₀ (ne_of_gt hr_pos) hnorm_r2
  have hres : 4 * (e1 ^ 2 - e1 * e2 + e2 ^ 2) ≤ 3 * r ^ 2 := by
    set x := 2 * e1
    set y := 2 * e2
    have h1 : 0 ≤ (r - x) * (r + x) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (r - y) * (r + y) := mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ (r + x) * (r + y) := mul_nonneg (by linarith) (by linarith)
    have h4 : 0 ≤ (r - x) * (r - y) := mul_nonneg (by linarith) (by linarith)
    have hid : 2 * (3 * r ^ 2 - 4 * (e1 ^ 2 - e1 * e2 + e2 ^ 2)) =
        2 * ((r - x) * (r + x)) + 2 * ((r - y) * (r + y)) + (r + x) * (r + y) + (r - x) * (r - y) := by
      dsimp only [x, y]; ring
    linarith
  have hglv : 4 * (k1 ^ 2 - k1 * k2 + k2 ^ 2) ≤ 3 * r := by
    have hmul : r * (4 * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) ≤ r * (3 * r) := by
      calc r * (4 * (k1 ^ 2 - k1 * k2 + k2 ^ 2))
          = 4 * (r * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
        _ = 4 * (e1 ^ 2 - e1 * e2 + e2 ^ 2) := by rw [hnorm]
        _ ≤ 3 * r ^ 2 := hres
        _ = r * (3 * r) := by ring
    exact le_of_mul_le_mul_left hmul hr_pos
  exact ⟨hnorm, hres, hglv⟩

end B27G_2
