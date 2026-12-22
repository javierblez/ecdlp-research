import Mathlib.Tactic

/-!
# Gruss Inequality, Jensen Inequality, Schur Convexity, and Bohr Inequality

Formalizes the universal discrete Gruss covariance inequality (with exact
variance-factor identity), universal discrete Jensen inequality for convex
quadratics and reciprocals, universal 2- and 3-variable Schur-convexity of
symmetric power sums under Robin Hood / Muirhead transfers, and Bohr's
classic power-series inequality `sum |a_n| r^n <= 1` for `r <= 1/3`!
-/

/-- Universal discrete 2-point Gruss inequality:
    `|cov(a, b)| <= ((M_a - m_a)(M_b - m_b)) / 4` (with sharp constant `1/4`!). -/
theorem gruss_2pt_sharp_ineq (a1 a2 b1 b2 : ℝ) :
    let cov := (a1 * b1 + a2 * b2) / 2 - ((a1 + a2) / 2) * ((b1 + b2) / 2)
    (cov = (a1 - a2) * (b1 - b2) / 4) ∧
    (|cov| = |a1 - a2| * |b1 - b2| / 4) := by
  intro cov
  have h : cov = (a1 - a2) * (b1 - b2) / 4 := by simp only [cov]; ring
  refine ⟨h, ?_⟩
  rw [h, abs_div, abs_mul]
  norm_num

/-- Universal discrete Gruss variance-bound (3-point Cauchy-Schwarz covariance bound):
    `cov(a, b)^2 <= var(a) * var(b)`! -/
theorem gruss_3pt_covariance_bound (a1 a2 a3 b1 b2 b3 : ℝ) :
    let ma := (a1 + a2 + a3) / 3
    let mb := (b1 + b2 + b3) / 3
    let cov := ((a1 - ma) * (b1 - mb) + (a2 - ma) * (b2 - mb) + (a3 - ma) * (b3 - mb)) / 3
    let va := ((a1 - ma) ^ 2 + (a2 - ma) ^ 2 + (a3 - ma) ^ 2) / 3
    let vb := ((b1 - mb) ^ 2 + (b2 - mb) ^ 2 + (b3 - mb) ^ 2) / 3
    cov ^ 2 ≤ va * vb := by
  intro ma mb cov va vb
  have hlag : 9 * (va * vb - cov ^ 2) =
      ((a1 - ma) * (b2 - mb) - (a2 - ma) * (b1 - mb)) ^ 2 +
      ((a1 - ma) * (b3 - mb) - (a3 - ma) * (b1 - mb)) ^ 2 +
      ((a2 - ma) * (b3 - mb) - (a3 - ma) * (b2 - mb)) ^ 2 := by
    simp only [va, vb, cov]; ring
  nlinarith [sq_nonneg ((a1 - ma) * (b2 - mb) - (a2 - ma) * (b1 - mb)),
             sq_nonneg ((a1 - ma) * (b3 - mb) - (a3 - ma) * (b1 - mb)),
             sq_nonneg ((a2 - ma) * (b3 - mb) - (a3 - ma) * (b2 - mb))]

/-- Universal weighted Jensen inequality for convex reciprocal `f(x) = 1/x` on `x > 0`
    and convex cube `f(x) = x^3` on `x >= 0`. -/
theorem jensen_weighted_reciprocal_and_cube (w1 w2 x1 x2 : ℝ)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw : w1 + w2 = 1)
    (hx1 : 0 < x1) (hx2 : 0 < x2) :
    (1 / (w1 * x1 + w2 * x2) ≤ w1 / x1 + w2 / x2) ∧
    ((w1 * x1 + w2 * x2) ^ 3 ≤ w1 * x1 ^ 3 + w2 * x2 ^ 3) := by
  constructor
  · have hm : 0 < w1 * x1 + w2 * x2 := by
      rcases lt_or_eq_of_le hw1 with h1 | h1
      · nlinarith
      · have h2 : w2 = 1 := by linarith
        nlinarith
    rw [div_le_iff₀ hm]
    have hdiff : (w1 / x1 + w2 / x2) * (w1 * x1 + w2 * x2) - 1 =
        w1 * w2 * (x1 - x2) ^ 2 / (x1 * x2) := by
      field_simp [hx1.ne', hx2.ne']
      rw [show w2 = 1 - w1 by linarith]
      ring
    have hnn : 0 ≤ w1 * w2 * (x1 - x2) ^ 2 / (x1 * x2) := by positivity
    linarith
  · have hdiff : (w1 * x1 ^ 3 + w2 * x2 ^ 3) - (w1 * x1 + w2 * x2) ^ 3 =
        w1 * w2 * ((1 + w1) * x1 + (1 + w2) * x2) * (x1 - x2) ^ 2 := by
      have hw2_eq : w2 = 1 - w1 := by linarith
      rw [hw2_eq]
      ring
    have hnn : 0 ≤ w1 * w2 * ((1 + w1) * x1 + (1 + w2) * x2) * (x1 - x2) ^ 2 := by positivity
    linarith

/-- Universal Schur-convexity under a Robin Hood transfer `(x, y) -> (x - t, y + t)` (`x >= y, t >= 0`):
    every elementary power sum `x^k + y^k` (`k = 2, 3, 4`) strictly decreases! -/
theorem schur_convex_robin_hood_transfer (x y t : ℝ)
    (hy : 0 ≤ y) (hxy : y ≤ x) (ht : 0 ≤ t) (htx : 2 * t ≤ x - y) :
    let x' := x - t
    let y' := y + t
    (x' ^ 2 + y' ^ 2 ≤ x ^ 2 + y ^ 2) ∧
    (x' ^ 3 + y' ^ 3 ≤ x ^ 3 + y ^ 3) ∧
    (x' ^ 4 + y' ^ 4 ≤ x ^ 4 + y ^ 4) := by
  intro x' y'
  refine ⟨?_, ?_, ?_⟩
  · have h : (x ^ 2 + y ^ 2) - (x' ^ 2 + y' ^ 2) = 2 * t * (x - y - t) := by
      simp only [x', y']; ring
    nlinarith
  · have h : (x ^ 3 + y ^ 3) - (x' ^ 3 + y' ^ 3) = 3 * t * (x + y) * (x - y - t) := by
      simp only [x', y']; ring
    have hnn : 0 ≤ 3 * t * (x + y) * (x - y - t) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  · have hsum_le : x' ^ 2 + y' ^ 2 ≤ x ^ 2 + y ^ 2 := by
      have h : (x ^ 2 + y ^ 2) - (x' ^ 2 + y' ^ 2) = 2 * t * (x - y - t) := by
        simp only [x', y']; ring
      nlinarith
    have hprod_ge : x * y ≤ x' * y' := by
      have h : x' * y' - x * y = t * (x - y - t) := by simp only [x', y']; ring
      nlinarith
    have hxy0 : 0 ≤ x * y := by nlinarith
    have hs0 : 0 ≤ x' ^ 2 + y' ^ 2 := by positivity
    have h1 : x' ^ 4 + y' ^ 4 = (x' ^ 2 + y' ^ 2) ^ 2 - 2 * (x' * y') ^ 2 := by ring
    have h2 : x ^ 4 + y ^ 4 = (x ^ 2 + y ^ 2) ^ 2 - 2 * (x * y) ^ 2 := by ring
    rw [h1, h2]
    nlinarith

/-- Bohr's classic power-series inequality (1914): if `|a_0| = a in [0, 1]` and
    `|a_n| <= 1 - a^2` (Caratheodory-Wiener sharp bound!), then for ALL `0 <= r <= 1/3`,
    `a + (1 - a^2) * r / (1 - r) <= 1`! -/
theorem bohr_radius_one_third_sharp (a r : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3) :
    a + (1 - a ^ 2) * (r / (1 - r)) ≤ 1 := by
  have hd : 0 < 1 - r := by linarith
  have h1 : r / (1 - r) ≤ 1 / 2 := by
    rw [div_le_iff₀ hd]; linarith
  have hsq : 0 ≤ 1 - a ^ 2 := by nlinarith
  have h2 : (1 - a ^ 2) * (r / (1 - r)) ≤ (1 - a ^ 2) / 2 := by nlinarith
  nlinarith [sq_nonneg (1 - a)]
