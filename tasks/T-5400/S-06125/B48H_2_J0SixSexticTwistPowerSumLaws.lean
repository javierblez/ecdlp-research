import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B48H_2

/-- `j = 0` Complete Six-Sextic-Twist Frobenius Trace Power-Sum (`k = 1..4`), Trace Product &
    Quadratic/Cubic/Sextic Group-Order Conservation Laws over ANY `Field F` (`2 ≠ 0`). -/
theorem j0_six_sextic_twist_power_sum_and_order_laws {F : Type*} [Field F]
    (p t y : F) (h2 : (2 : F) ≠ 0) (hcorn : 4 * p = t ^ 2 + 3 * y ^ 2) :
    let t0 := t
    let t1 := (t + 3 * y) / 2
    let t2 := (-t + 3 * y) / 2
    let t3 := -t
    let t4 := (-t - 3 * y) / 2
    let t5 := (t - 3 * y) / 2
    let N0 := p + 1 - t0; let N1 := p + 1 - t1; let N2 := p + 1 - t2
    let N3 := p + 1 - t3; let N4 := p + 1 - t4; let N5 := p + 1 - t5
    (t0 + t1 + t2 + t3 + t4 + t5 = 0) ∧
    (t0 ^ 2 + t1 ^ 2 + t2 ^ 2 + t3 ^ 2 + t4 ^ 2 + t5 ^ 2 = 12 * p) ∧
    (t0 ^ 3 + t1 ^ 3 + t2 ^ 3 + t3 ^ 3 + t4 ^ 3 + t5 ^ 3 = 0) ∧
    (t0 ^ 4 + t1 ^ 4 + t2 ^ 4 + t3 ^ 4 + t4 ^ 4 + t5 ^ 4 = 36 * p ^ 2) ∧
    (t0 * t1 * t2 * t3 * t4 * t5 = -t ^ 2 * (t ^ 2 - 9 * y ^ 2) ^ 2 / 16) ∧
    (N0 + N3 = 2 * (p + 1) ∧ N1 + N4 = 2 * (p + 1) ∧ N2 + N5 = 2 * (p + 1)) ∧
    (N0 + N2 + N4 = 3 * (p + 1) ∧ N1 + N3 + N5 = 3 * (p + 1)) ∧
    (N0 + N1 + N2 + N3 + N4 + N5 = 6 * (p + 1) ∧
     (N0 - (p + 1)) ^ 2 + (N1 - (p + 1)) ^ 2 + (N2 - (p + 1)) ^ 2 +
     (N3 - (p + 1)) ^ 2 + (N4 - (p + 1)) ^ 2 + (N5 - (p + 1)) ^ 2 = 12 * p) := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero 2 h2
  have h16 : (16 : F) ≠ 0 := by rw [show (16 : F) = 2 ^ 4 by ring]; exact pow_ne_zero 4 h2
  have hp : p = (t ^ 2 + 3 * y ^ 2) / 4 := by
    rw [eq_div_iff h4, mul_comm p 4, hcorn]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · field_simp [h2]; ring
  · rw [hp]; field_simp [h2, h4]; ring
  · field_simp [h2]; ring
  · rw [hp]; field_simp [h2, h4, h16]; ring
  · field_simp [h2, h16]; ring
  · ring
  · field_simp [h2]; ring
  · field_simp [h2]; ring
  · field_simp [h2]; ring
  · field_simp [h2]; ring
  · field_simp [h2]; ring
  · rw [hp]; field_simp [h2, h4]; ring

end B48H_2
