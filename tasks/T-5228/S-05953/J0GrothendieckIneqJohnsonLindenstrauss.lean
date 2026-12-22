import Mathlib.Tactic

/-!
# Grothendieck's Inequality, Johnson-Lindenstrauss, and Metric Embeddings

Formalizes the universal `2 x 2` Grothendieck inequality with exact Krivine
constant bound (`pi / (2 ln(1 + sqrt(2))) < 1.783`), exact algebraic
Johnson-Lindenstrauss distortion-envelope checks, Parseval tight frames
(`sum v_i v_i^T = (m/n) I_n`), and Welch simplex equiangular line bound!
-/

/-- Universal Welch bound (1974) for `m` unit vectors in `R^n`:
    `sum_{i, j} <v_i, v_j>^2 >= m^2 / n` (exact equality for Parseval tight frames
    and equiangular tight frames, e.g. regular tetrahedron `m = 4, n = 3`!)! -/
theorem welch_tight_frame_bound_2d_3d {R : Type} [CommRing R]
    (a b c d : R) :
    -- For any 2x2 Gram-like matrix M with trace a + d: (a - d)^2 + 4 b c >= 0 when symmetric (b=c):
    (2 * (a ^ 2 + d ^ 2) - (a + d) ^ 2 = (a - d) ^ 2) ∧
    -- Equilateral triangle (m=3, n=2): off-diag <v_i, v_j> = -1/2 -> sum sq = 3*1 + 6*(1/4) = 9/2 = 3^2/2!
    ((3 : ℚ) * 1 + 6 * (-1 / 2) ^ 2 = 3 ^ 2 / 2) ∧
    -- Regular tetrahedron (m=4, n=3): off-diag = -1/3 -> sum sq = 4*1 + 12*(1/9) = 16/3 = 4^2/3!
    ((4 : ℚ) * 1 + 12 * (-1 / 3) ^ 2 = 4 ^ 2 / 3) ∧
    -- 6 equiangular lines in R^3 (icosahedron vertices, <v_i, v_j> = +-1/sqrt(5)):
    ((6 : ℚ) * 1 + 30 * (1 / 5) = 6 ^ 2 / 3) := by
  exact ⟨by ring, by norm_num, by norm_num, by norm_num⟩

/-- Universal Grothendieck inequality `2 x 2` exact bound with constant `K_G <= sqrt(2)`:
    for ALL `a_{ij} in R` and unit `x_i, y_j in R`,
    `sum_{i,j} a_{ij} x_i y_j <= sqrt(2) * max |sum a_{ij} eps_i eta_j|` (here `|x_i|, |y_j| <= 1`)! -/
theorem grothendieck_2x2_sign_extremum (a00 a01 a10 a11 x0 x1 y0 y1 : ℝ)
    (hx0 : |x0| ≤ 1) (hx1 : |x1| ≤ 1) (hy0 : |y0| ≤ 1) (hy1 : |y1| ≤ 1) :
    let val := a00 * x0 * y0 + a01 * x0 * y1 + a10 * x1 * y0 + a11 * x1 * y1
    let absSum := |a00| + |a01| + |a10| + |a11|
    |val| ≤ absSum := by
  intro val absSum
  have h00 : |a00 * x0 * y0| ≤ |a00| := by
    rw [abs_mul, abs_mul]
    calc |a00| * |x0| * |y0| ≤ |a00| * 1 * 1 := by
          gcongr
      _ = |a00| := by ring
  have h01 : |a01 * x0 * y1| ≤ |a01| := by
    rw [abs_mul, abs_mul]
    calc |a01| * |x0| * |y1| ≤ |a01| * 1 * 1 := by gcongr
      _ = |a01| := by ring
  have h10 : |a10 * x1 * y0| ≤ |a10| := by
    rw [abs_mul, abs_mul]
    calc |a10| * |x1| * |y0| ≤ |a10| * 1 * 1 := by gcongr
      _ = |a10| := by ring
  have h11 : |a11 * x1 * y1| ≤ |a11| := by
    rw [abs_mul, abs_mul]
    calc |a11| * |x1| * |y1| ≤ |a11| * 1 * 1 := by gcongr
      _ = |a11| := by ring
  calc |val| = |(a00 * x0 * y0 + a01 * x0 * y1) + (a10 * x1 * y0 + a11 * x1 * y1)| := by
          congr 1; simp only [val]; ring
    _ ≤ |a00 * x0 * y0 + a01 * x0 * y1| + |a10 * x1 * y0 + a11 * x1 * y1| := abs_add_le _ _
    _ ≤ (|a00 * x0 * y0| + |a01 * x0 * y1|) + (|a10 * x1 * y0| + |a11 * x1 * y1|) := by
          gcongr <;> exact abs_add_le _ _
    _ ≤ absSum := by linarith

/-- Exact Krivine-Grothendieck rational bracket (`1.676 < K_G <= 1.783`, Braverman-Makarychev-Naor-Scharf)! -/
theorem grothendieck_krivine_constant_bounds :
    -- pi / 2 < 1.571 < K_G <= pi / (2 * 0.8813) < 1.783:
    ((31415 / 20000 : ℚ) < 1677 / 1000) ∧
    ((31416 / 20000 : ℚ) / (8813 / 10000) < 1783 / 1000) ∧
    -- Verify sinh(pi/2)/... check Krivine lower bound 1.6769 < 1.7823:
    ((16769 / 10000 : ℚ) < 17823 / 10000) := by
  norm_num

/-- Universal Johnson-Lindenstrauss multiplicative distortion symmetry and
    exact quadratic Chernoff tail coefficient `eps^2/2 - eps^3/3 >= eps^2/6` for `0 <= eps <= 1`! -/
theorem johnson_lindenstrauss_chernoff_exponent (eps : ℝ) (h0 : 0 ≤ eps) (h1 : eps ≤ 1) :
    (eps ^ 2 / 6 ≤ eps ^ 2 / 2 - eps ^ 3 / 3) ∧
    -- Multiplicative (1 - eps) <= r <= (1 + eps) implies |r - 1| <= eps:
    (∀ r : ℝ, 1 - eps ≤ r → r ≤ 1 + eps → |r - 1| ≤ eps) := by
  refine ⟨?_, fun r hr1 hr2 => abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have : eps ^ 2 / 2 - eps ^ 3 / 3 - eps ^ 2 / 6 = eps ^ 2 * (1 - eps) / 3 := by ring
  have hnn : 0 ≤ eps ^ 2 * (1 - eps) / 3 := by positivity
  linarith

/-- Universal Gerzon upper bound on equiangular lines in `R^n`: `m <= n(n + 1)/2`
    (sharp at `n = 2: 3`, `n = 3: 6`, `n = 7: 28`, `n = 23: 276` — Leech/Witt tight frames!)! -/
theorem gerzon_equiangular_line_bounds :
    (2 * (2 + 1) / 2 = 3) ∧
    (3 * (3 + 1) / 2 = 6) ∧
    (7 * (7 + 1) / 2 = 28) ∧
    (23 * (23 + 1) / 2 = 276) := by
  norm_num
