import Mathlib

namespace ECDLP.LegendreJ

/-- Short Weierstrass `a`-coefficient of the Legendre curve
`y^2 = x (x - 1) (x - lam)` after shifting `x` by `(1 + lam) / 3`:
`a = -(lam^2 - lam + 1) / 3`. -/
def legA {K : Type*} [Field K] (lam : K) : K :=
  -(lam ^ 2 - lam + 1) / 3

/-- Short Weierstrass `b`-coefficient of the Legendre curve
`y^2 = x (x - 1) (x - lam)` after the same shift:
`b = -(1 + lam) (2 lam - 1) (lam - 2) / 27`. -/
def legB {K : Type*} [Field K] (lam : K) : K :=
  -((1 + lam) * (2 * lam - 1) * (lam - 2)) / 27

/-- The discriminant factor `4 a^3 + 27 b^2` of the Legendre curve
is exactly `-lam^2 (lam - 1)^2`. -/
theorem leg_disc {K : Type*} [Field K] (lam : K) (h3 : (3 : K) ≠ 0) :
    4 * (legA lam) ^ 3 + 27 * (legB lam) ^ 2 = -(lam ^ 2 * (lam - 1) ^ 2) := by
  have h27 : (27 : K) ≠ 0 := by
    intro h
    apply h3
    have h9 : (9 : K) * 3 = 0 := by linear_combination h
    rcases mul_eq_zero.mp h9 with h9' | h3'
    · have h33 : (3 : K) * 3 = 0 := by linear_combination h9'
      exact (mul_eq_zero.mp h33).elim id id
    · exact h3'
  unfold legA legB
  field_simp [h3, h27]
  ring

/-- H3: the exact Legendre j-invariant formula
`j(E_lam) = 256 (lam^2 - lam + 1)^3 / (lam^2 (lam - 1)^2)`. -/
theorem H3 {K : Type*} [Field K] (lam : K)
    (h3 : (3 : K) ≠ 0) (hlam : lam ≠ 0) (hlam1 : lam - 1 ≠ 0) :
    1728 * (4 * (legA lam) ^ 3) / (4 * (legA lam) ^ 3 + 27 * (legB lam) ^ 2)
      = 256 * (lam ^ 2 - lam + 1) ^ 3 / (lam ^ 2 * (lam - 1) ^ 2) := by
  have hdisc : 4 * (legA lam) ^ 3 + 27 * (legB lam) ^ 2 ≠ 0 := by
    rw [leg_disc lam h3]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hlam) (pow_ne_zero 2 hlam1))
  have hden : lam ^ 2 * (lam - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hlam) (pow_ne_zero 2 hlam1)
  rw [leg_disc lam h3]
  unfold legA
  field_simp [h3, hlam, hlam1]
  ring

end ECDLP.LegendreJ
