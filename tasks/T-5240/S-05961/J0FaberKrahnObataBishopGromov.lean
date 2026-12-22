import Mathlib.Tactic

/-!
# Faber-Krahn, Lichnerowicz-Obata, Bishop-Gromov, and Bonnet-Myers

Formalizes exact algebraic comparison theorems: rectangle-vs-square and 3D-box-vs-cube
Faber-Krahn Dirichlet eigenvalue minima, sharp Lichnerowicz-Obata equality on round
spheres `S^n`, Bishop-Gromov quadratic area-cap comparison, and Bonnet-Myers diameter
scaling invariance.
-/

/-- 2D Faber-Krahn comparison for rectangles of fixed area `A = a * b`:
    `1/a^2 + 1/b^2 >= 2 / (a * b)` with exact equality iff `a = b` (square minimizes `lambda_1`). -/
theorem faber_krahn_rectangle_vs_square {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b : K) (ha : 0 < a) (hb : 0 < b) :
    2 / (a * b) ≤ 1 / a ^ 2 + 1 / b ^ 2 ∧
    (1 / a ^ 2 + 1 / b ^ 2 = 2 / (a * b) ↔ a = b) := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hden : 0 < a ^ 2 * b ^ 2 := by positivity
  have hdiff : 1 / a ^ 2 + 1 / b ^ 2 - 2 / (a * b) = (a - b) ^ 2 / (a ^ 2 * b ^ 2) := by
    field_simp [ha0, hb0]; ring
  constructor
  · have hnn : 0 ≤ (a - b) ^ 2 / (a ^ 2 * b ^ 2) := div_nonneg (sq_nonneg _) (le_of_lt hden)
    linarith
  · constructor
    · intro h
      have hz : (a - b) ^ 2 / (a ^ 2 * b ^ 2) = 0 := by linarith
      have hsq : (a - b) ^ 2 = 0 := (div_eq_zero_iff.mp hz).resolve_right (ne_of_gt hden)
      have hab : a - b = 0 := sq_eq_zero_iff.mp hsq
      linarith
    · intro h; subst h; field_simp [ha0]; ring

/-- 3D Faber-Krahn box comparison via symmetric AM-GM factorization:
    for positive `x, y, z` (representing `1/a^{2/3}, 1/b^{2/3}, 1/c^{2/3}`),
    `x^3 + y^3 + z^3 >= 3 * x * y * z`. -/
theorem faber_krahn_box_3d_cube_min {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y z : K) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3 * x * y * z ≤ x ^ 3 + y ^ 3 + z ^ 3 := by
  have hid : x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z =
      (1 / 2 : K) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by ring
  have hnn : 0 ≤ (1 / 2 : K) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by
    positivity
  linarith

/-- Lichnerowicz-Obata sharpness on the round sphere `S^n` (`n >= 2`):
    `Ric = (n - 1) g`, `lambda_1 = n` achieves exact equality `n * (n - 1) / (n - 1) = n`,
    and strictly exceeds `n - 1`. -/
theorem lichnerowicz_obata_sphere_sharp (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℚ) * ((n : ℚ) - 1) / ((n : ℚ) - 1) = (n : ℚ)) ∧
    ((n : ℚ) - 1 < (n : ℚ)) ∧
    ((n : ℚ) * ((n : ℚ) + 1) = (n : ℚ) ^ 2 + (n : ℚ)) := by
  have hn1 : (n : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  refine ⟨by field_simp [hn1], by linarith, by ring⟩

/-- Bishop-Gromov discrete volume-ratio comparison for the unit 2-sphere cap:
    using `1 - r^2/2 + r^4/24` as the degree-4 Taylor upper bound on `1 - cos r`,
    the ratio `2 * (r^2/2 - r^4/24) / r^2 = 1 - r^2/12` is strictly decreasing for `r > 0`
    and strictly below the Euclidean value `1`. -/
theorem bishop_gromov_sphere_cap_ratio {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r1 r2 : K) (h1 : 0 < r1) (h12 : r1 < r2) :
    let ratio (r : K) := 1 - r ^ 2 / 12
    ratio r2 < ratio r1 ∧ ratio r1 < 1 := by
  intro ratio
  have hsq : r1 ^ 2 < r2 ^ 2 := by nlinarith
  have hpos : 0 < r1 ^ 2 := by positivity
  simp only [ratio]
  constructor <;> linarith

/-- Bonnet-Myers diameter and first-eigenvalue scale invariance on `S^n(R)`:
    under metric rescaling `R -> c * R` (`c > 0`), `diam` scales by `c`,
    `lambda_1` scales by `c^{-2}`, and `lambda_1 * diam^2` is scale-invariant. -/
theorem bonnet_myers_scale_invariance {K : Type} [Field K] [CharZero K]
    (n R c pi : K) (hR : R ≠ 0) (hc : c ≠ 0) :
    let diam (r : K) := pi * r
    let lam1 (r : K) := n / r ^ 2
    diam (c * R) = c * diam R ∧
    lam1 (c * R) = lam1 R / c ^ 2 ∧
    lam1 (c * R) * (diam (c * R)) ^ 2 = lam1 R * (diam R) ^ 2 ∧
    lam1 R * (diam R) ^ 2 = n * pi ^ 2 := by
  intro diam lam1
  refine ⟨by simp only [diam]; ring, ?_, ?_, ?_⟩
  · simp only [lam1]; field_simp [hR, hc]
  · simp only [lam1, diam]; field_simp [hR, hc]
  · simp only [lam1, diam]; field_simp [hR]
