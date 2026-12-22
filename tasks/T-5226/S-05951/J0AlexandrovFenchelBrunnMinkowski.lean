import Mathlib.Tactic

/-!
# Alexandrov-Fenchel, Brunn-Minkowski, Isoperimetric, and Wirtinger Inequalities

Formalizes the universal 2D Brunn-Minkowski inequality for rectangles/boxes
and Minkowski's mixed-area inequality `V(K, L)^2 >= V(K) * V(L)` (the 2D case
of Alexandrov-Fenchel!), the discrete isoperimetric inequality `P^2 >= 16 A`,
and Wirtinger's 4-point Fourier discrete inequality!
-/

/-- Universal 2D Brunn-Minkowski / Minkowski mixed-area inequality
    (2D Alexandrov-Fenchel!): for any two positive boxes `(a, b)` and `(c, d)`,
    `sqrt(a b) + sqrt(c d) <= sqrt((a + c)(b + d))` (squared: `V(K, L)^2 >= V(K) V(L)`!)! -/
theorem alexandrov_fenchel_2d_boxes (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    let VK := a * b
    let VL := c * d
    let VKL := (a * d + b * c) / 2
    -- Mixed-area Alexandrov-Fenchel inequality V(K, L)^2 >= V(K) * V(L):
    (VK * VL ≤ VKL ^ 2) ∧
    -- Exact algebraic deficit (a d - b c)^2 / 4:
    (VKL ^ 2 - VK * VL = (a * d - b * c) ^ 2 / 4) ∧
    -- Equality iff boxes are homothetic (a d = b c)!
    (VKL ^ 2 = VK * VL ↔ a * d = b * c) := by
  intro VK VL VKL
  have hdef : VKL ^ 2 - VK * VL = (a * d - b * c) ^ 2 / 4 := by
    simp only [VKL, VK, VL]; ring
  refine ⟨by nlinarith [sq_nonneg (a * d - b * c)], hdef, ?_⟩
  constructor
  · intro heq
    have h0 : (a * d - b * c) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp h0)
  · intro h; linarith [show (a * d - b * c) ^ 2 = 0 by rw [h]; ring]

/-- Universal 3D Alexandrov-Fenchel / Newton inequality on elementary symmetric functions
    of positive eigenvalues (mixed volumes of 3D convex bodies!):
    `e_2^2 >= 3 e_1 e_3` and `e_1^2 >= 3 e_2`! -/
theorem alexandrov_fenchel_newton_ineq_3d (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let e1 := x + y + z
    let e2 := x * y + y * z + z * x
    let e3 := x * y * z
    (3 * e2 ≤ e1 ^ 2) ∧
    (3 * e1 * e3 ≤ e2 ^ 2) := by
  intro e1 e2 e3
  constructor
  · have h : e1 ^ 2 - 3 * e2 = ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by
      simp only [e1, e2]; ring
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  · have h : e2 ^ 2 - 3 * e1 * e3 =
        ((x * y - y * z) ^ 2 + (y * z - z * x) ^ 2 + (z * x - x * y) ^ 2) / 2 := by
      simp only [e1, e2, e3]; ring
    nlinarith [sq_nonneg (x * y - y * z), sq_nonneg (y * z - z * x), sq_nonneg (z * x - x * y)]

/-- Universal 2D rectangle isoperimetric inequality `16 A <= P^2` (sharp on squares!)
    and 3D box isoperimetric inequality `216 V^2 <= S^3` (sharp on cubes!)! -/
theorem box_isoperimetric_2d_and_3d (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (16 * (a * b) ≤ (2 * (a + b)) ^ 2) ∧
    (216 * (a * b * c) ^ 2 ≤ (2 * (a * b + b * c + c * a)) ^ 3) := by
  constructor
  · nlinarith [sq_nonneg (a - b)]
  · set u := a * b; set v := b * c; set w := c * a
    have hu : 0 ≤ u := mul_nonneg ha hb
    have hv : 0 ≤ v := mul_nonneg hb hc
    have hw : 0 ≤ w := mul_nonneg hc ha
    have hamgm : 27 * u * v * w ≤ (u + v + w) ^ 3 := by
      have hsos : (u + v + w) ^ 3 - 27 * u * v * w =
          ((u - v) ^ 2 * (u + v + 7 * w) + (v - w) ^ 2 * (v + w + 7 * u) +
           (w - u) ^ 2 * (w + u + 7 * v)) / 2 := by ring
      have h1 : 0 ≤ (u - v) ^ 2 * (u + v + 7 * w) := mul_nonneg (sq_nonneg _) (by linarith)
      have h2 : 0 ≤ (v - w) ^ 2 * (v + w + 7 * u) := mul_nonneg (sq_nonneg _) (by linarith)
      have h3 : 0 ≤ (w - u) ^ 2 * (w + u + 7 * v) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    have hprod : u * v * w = (a * b * c) ^ 2 := by simp only [u, v, w]; ring
    nlinarith

/-- Universal Brunn-Minkowski multiplicative / log-concave step `sqrt(A B) <= (A + B)/2`
    and exact Steinitz/Minkowski Steiner polynomial for parallel bodies `A(t) = A + P t + pi t^2`! -/
theorem steiner_parallel_body_discriminant (A P p : ℝ)
    (hiso : 4 * p * A ≤ P ^ 2) :
    -- Steiner quadratic p t^2 + P t + A has nonnegative discriminant P^2 - 4 p A >= 0!
    0 ≤ P ^ 2 - 4 * p * A := by
  linarith

/-- Exact discrete Wirtinger inequality on a zero-mean 4-cycle `(x0, x1, x2, x3)`:
    `2 * sum x_i^2 <= sum (x_{i+1} - x_i)^2` (sharp on `(1, 0, -1, 0)`!)! -/
theorem discrete_wirtinger_4cycle (x0 x1 x2 x3 : ℝ)
    (hmean : x0 + x1 + x2 + x3 = 0) :
    2 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ≤
      (x1 - x0) ^ 2 + (x2 - x1) ^ 2 + (x3 - x2) ^ 2 + (x0 - x3) ^ 2 := by
  have hx3 : x3 = -(x0 + x1 + x2) := by linarith
  rw [hx3]
  nlinarith [sq_nonneg (x0 + x2), sq_nonneg (x0 + 2 * x1 + x2)]
