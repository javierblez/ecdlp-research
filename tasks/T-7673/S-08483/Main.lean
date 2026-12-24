import Mathlib

namespace ECDLP.R898J0

/-- Eisenstein norm `x^2 - x y + y^2`. -/
def eNorm (x y : ℤ) : ℤ := x ^ 2 - x * y + y ^ 2

/-- Multiplication in `Z[omega]`, `omega^2 + omega + 1 = 0`. -/
def eMul (a b c d : ℤ) : ℤ × ℤ :=
  (a * c - b * d, a * d + b * c - b * d)

lemma eNorm_diag (m : ℤ) : eNorm m (-m) = 3 * m ^ 2 := by
  unfold eNorm
  ring

/-- Factorized norm of the quotient residual `(m - p.1, 0 - p.2)` for
`gamma = (m, -m)` and `p = eMul q1 q2 m (-m)`. -/
lemma residual_norm_factor (m q1 q2 : ℤ) :
    eNorm (m - (eMul q1 q2 m (-m)).1) (0 - (eMul q1 q2 m (-m)).2) =
      m ^ 2 * (3 * q1 ^ 2 - 3 * q1 * q2 - 3 * q1 + 3 * q2 ^ 2 + 1) := by
  unfold eNorm eMul
  ring

lemma residual_quadratic_ge_one (q1 q2 : ℤ) :
    1 ≤ 3 * q1 ^ 2 - 3 * q1 * q2 - 3 * q1 + 3 * q2 ^ 2 + 1 := by
  let G : ℤ := q1 ^ 2 - q1 * q2 - q1 + q2 ^ 2
  have hG : 0 ≤ G := by
    have h4G : 4 * G = (2 * q2 - q1) ^ 2 + 3 * q1 ^ 2 - 4 * q1 := by
      dsimp [G]
      ring
    rcases le_or_gt q1 0 with hq1 | hq1
    · have hsq : 0 ≤ (2 * q2 - q1) ^ 2 := sq_nonneg _
      have hterm : 0 ≤ 3 * q1 ^ 2 - 4 * q1 := by nlinarith [sq_nonneg q1]
      nlinarith [h4G, hsq, hterm]
    · by_cases hq1eq : q1 = 1
      · subst q1
        have hsq : 0 ≤ (2 * q2 - 2) ^ 2 := sq_nonneg _
        have hsq2 : 0 ≤ (2 * q2) ^ 2 := sq_nonneg _
        -- 4 G = (2 q2 - 1)^2 - 1 = 4 q2 (q2 - 1) >= 0 for integer q2
        rcases le_or_gt q2 0 with hq2 | hq2
        · have hprod : 0 ≤ q2 * (q2 - 1) := by nlinarith
          nlinarith [h4G]
        · have hq2' : 1 ≤ q2 := by omega
          have hprod : 0 ≤ q2 * (q2 - 1) := by nlinarith
          nlinarith [h4G]
      · have hq1ge2 : 2 ≤ q1 := by omega
        have hsq : 0 ≤ (2 * q2 - q1) ^ 2 := sq_nonneg _
        have hterm : 0 ≤ 3 * q1 ^ 2 - 4 * q1 := by nlinarith
        nlinarith [h4G, hsq, hterm]
  dsimp [G] at hG
  linarith

/-- Sharpness of the hexagonal Voronoi 1/3 division constant at
`gamma = (m, -m)`: `eNorm m (-m) = 3 m^2` and for every quotient `(q1,q2)`,
`eNorm m (-m) ≤ 3 * eNorm (m - p.1) (0 - p.2)` where
`p = eMul q1 q2 m (-m)`. -/
theorem sharpness_quotient (m : ℤ) (hm : 0 < m) (q1 q2 : ℤ) :
    eNorm m (-m) = 3 * m ^ 2 ∧
      eNorm m (-m) ≤
        3 * eNorm (m - (eMul q1 q2 m (-m)).1) (0 - (eMul q1 q2 m (-m)).2) := by
  constructor
  · exact eNorm_diag m
  · rw [eNorm_diag m, residual_norm_factor]
    have hF := residual_quadratic_ge_one q1 q2
    have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
    have hm2pos : 0 < m ^ 2 := by positivity
    have hprod : m ^ 2 ≤ m ^ 2 * (3 * q1 ^ 2 - 3 * q1 * q2 - 3 * q1 + 3 * q2 ^ 2 + 1) := by
      have := mul_le_mul_of_nonneg_left hF hm2
      simpa using this
    have htriple : 3 * m ^ 2 ≤
        3 * (m ^ 2 * (3 * q1 ^ 2 - 3 * q1 * q2 - 3 * q1 + 3 * q2 ^ 2 + 1)) := by
      exact mul_le_mul_of_nonneg_left hprod (by norm_num)
    exact htriple

/-- Equality case: at the quotient `(1,0)` the residual has `eNorm = m^2`, so
`eNorm gamma = 3 * eNorm residual`; this shows the constant `3` cannot be
improved. -/
theorem sharpness_attained (m : ℤ) (_hm : 0 < m) :
    eNorm (m - (eMul 1 0 m (-m)).1) (0 - (eMul 1 0 m (-m)).2) = m ^ 2 ∧
      eNorm m (-m) =
        3 * eNorm (m - (eMul 1 0 m (-m)).1) (0 - (eMul 1 0 m (-m)).2) := by
  constructor
  · rw [residual_norm_factor]
    norm_num
  · rw [eNorm_diag m]
    rw [residual_norm_factor]
    norm_num

/-- Exact coordinate projection bound: if `3 * eNorm k1 k2 ≤ r`, then
`9 * k1^2 ≤ 4 r` and `9 * k2^2 ≤ 4 r`. -/
theorem coordinate_projection_bound (k1 k2 r : ℤ)
    (hr : 3 * eNorm k1 k2 ≤ r) :
    9 * k1 ^ 2 ≤ 4 * r ∧ 9 * k2 ^ 2 ≤ 4 * r := by
  have hx4 : 4 * eNorm k1 k2 = 3 * k1 ^ 2 + (k1 - 2 * k2) ^ 2 := by
    unfold eNorm
    ring
  have hy4 : 4 * eNorm k1 k2 = 3 * k2 ^ 2 + (2 * k1 - k2) ^ 2 := by
    unfold eNorm
    ring
  have hsq1 : 0 ≤ (k1 - 2 * k2) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (2 * k1 - k2) ^ 2 := sq_nonneg _
  have hx : 3 * k1 ^ 2 ≤ 4 * eNorm k1 k2 := by nlinarith [hx4, hsq1]
  have hy : 3 * k2 ^ 2 ≤ 4 * eNorm k1 k2 := by nlinarith [hy4, hsq2]
  constructor <;> linarith [hx, hy, hr]

end ECDLP.R898J0
