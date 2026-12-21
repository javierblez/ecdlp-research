import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# R143.2: 3-Term Cauchy-Schwarz Evaluation Bound for Coppersmith Polynomials
For any integers `c0, c1, c2, x0, X` with `x0^2 <= X^2`,
`(c0 + c1 * x0 + c2 * x0^2)^2 <= 3 * (c0^2 + (c1 * X)^2 + (c2 * X^2)^2)`.
-/

theorem howgrave_cauchy_schwarz_eval
    (c0 c1 c2 x0 X : ℤ)
    (hx : x0 ^ 2 ≤ X ^ 2) :
    (c0 + c1 * x0 + c2 * x0 ^ 2) ^ 2 ≤ 3 * (c0 ^ 2 + (c1 * X) ^ 2 + (c2 * X ^ 2) ^ 2) := by
  have hcs : (c0 + c1 * x0 + c2 * x0 ^ 2) ^ 2 ≤
      3 * (c0 ^ 2 + (c1 * x0) ^ 2 + (c2 * x0 ^ 2) ^ 2) := by
    have hsq : 0 ≤ (c0 - c1 * x0) ^ 2 + (c0 - c2 * x0 ^ 2) ^ 2 + (c1 * x0 - c2 * x0 ^ 2) ^ 2 := by
      have s1 := sq_nonneg (c0 - c1 * x0)
      have s2 := sq_nonneg (c0 - c2 * x0 ^ 2)
      have s3 := sq_nonneg (c1 * x0 - c2 * x0 ^ 2)
      linarith
    have hid : 3 * (c0 ^ 2 + (c1 * x0) ^ 2 + (c2 * x0 ^ 2) ^ 2) - (c0 + c1 * x0 + c2 * x0 ^ 2) ^ 2 =
        (c0 - c1 * x0) ^ 2 + (c0 - c2 * x0 ^ 2) ^ 2 + (c1 * x0 - c2 * x0 ^ 2) ^ 2 := by ring
    linarith
  have h1 : (c1 * x0) ^ 2 ≤ (c1 * X) ^ 2 := by
    have he1 : (c1 * x0) ^ 2 = c1 ^ 2 * x0 ^ 2 := by ring
    have he2 : (c1 * X) ^ 2 = c1 ^ 2 * X ^ 2 := by ring
    rw [he1, he2]; exact mul_le_mul_of_nonneg_left hx (sq_nonneg c1)
  have hx4 : x0 ^ 4 ≤ X ^ 4 := by
    have hx0 : 0 ≤ x0 ^ 2 := sq_nonneg x0
    have hX0 : 0 ≤ X ^ 2 := sq_nonneg X
    have : x0 ^ 2 * x0 ^ 2 ≤ X ^ 2 * X ^ 2 := mul_le_mul hx hx hx0 hX0
    have e1 : x0 ^ 4 = x0 ^ 2 * x0 ^ 2 := by ring
    have e2 : X ^ 4 = X ^ 2 * X ^ 2 := by ring
    rw [e1, e2]; exact this
  have h2 : (c2 * x0 ^ 2) ^ 2 ≤ (c2 * X ^ 2) ^ 2 := by
    have he1 : (c2 * x0 ^ 2) ^ 2 = c2 ^ 2 * x0 ^ 4 := by ring
    have he2 : (c2 * X ^ 2) ^ 2 = c2 ^ 2 * X ^ 4 := by ring
    rw [he1, he2]; exact mul_le_mul_of_nonneg_left hx4 (sq_nonneg c2)
  linarith
