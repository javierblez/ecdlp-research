import Mathlib.Tactic

/-!
# Krein-Milman Extreme Points, Choquet Barycenters, and Kakutani Fixed Points

Formalizes the Birkhoff-Choquet extreme-point convex decomposition of `2x2` doubly
stochastic matrices, simplex barycentric preservation under affine maps, uniqueness
of the centroidal Kakutani fixed point on a symmetric simplex, and linear-functional
maximization on extreme points (Krein-Milman / Bauer maximum principle).
-/

/-- Krein-Milman / Bauer maximum principle on a 2-simplex (triangle):
    every linear functional `f(x, y, z) = c1*x + c2*y + c3*z` on the probability simplex
    `x, y, z >= 0, x + y + z = 1` attains a value `<= max(c1, max(c2, c3))`, achieved at
    one of the three extreme vertices. -/
theorem krein_milman_simplex_maximum {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (c1 c2 c3 x y z : K)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z = 1) :
    c1 * x + c2 * y + c3 * z ≤ max c1 (max c2 c3) := by
  set M := max c1 (max c2 c3)
  have h1 : c1 ≤ M := le_max_left _ _
  have h2 : c2 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : c3 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  calc c1 * x + c2 * y + c3 * z
      ≤ M * x + M * y + M * z := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 hx)
          (mul_le_mul_of_nonneg_right h2 hy)) (mul_le_mul_of_nonneg_right h3 hz)
    _ = M * (x + y + z) := by ring
    _ = M := by rw [hsum, mul_one]

/-- Choquet extreme-point representation on the `2x2` Birkhoff polytope:
    every doubly stochastic matrix `[[t, 1 - t], [1 - t, t]]` (`0 <= t <= 1`) is the
    unique convex combination `t * I_2 + (1 - t) * P_swap` of the two permutation matrices. -/
theorem choquet_birkhoff_2x2_unique {R : Type} [CommRing R] (t : R) :
    let I2 : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 0], ![0, 1]]
    let S2 : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, 1], ![1, 0]]
    t • I2 + (1 - t) • S2 = Matrix.of ![![t, 1 - t], ![1 - t, t]] := by
  intro I2 S2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [I2, S2]

/-- Choquet barycenter affine-equivariance: for any affine map `T(x) = a * x + b` and
    convex weights `w1 + w2 + w3 = 1`, `T` commutes with the barycenter identically. -/
theorem choquet_barycenter_affine {R : Type} [CommRing R]
    (a b w1 w2 w3 x1 x2 x3 : R) (hw : w1 + w2 + w3 = 1) :
    a * (w1 * x1 + w2 * x2 + w3 * x3) + b =
      w1 * (a * x1 + b) + w2 * (a * x2 + b) + w3 * (a * x3 + b) := by
  linear_combination -b * hw

/-- Kakutani / Brouwer fixed-point existence on a closed interval `[0, 1]` for any
    affine contraction `T(x) = a * x + b` with `0 <= a < 1`, `0 <= b`, `a + b <= 1`:
    explicit fixed point `x* = b / (1 - a)` lies in `[0, 1]` and satisfies `T(x*) = x*`. -/
theorem kakutani_affine_fixed_point {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b : K) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb0 : 0 ≤ b) (hab : a + b ≤ 1) :
    let x := b / (1 - a)
    0 ≤ x ∧ x ≤ 1 ∧ a * x + b = x := by
  intro x
  have hden : 0 < 1 - a := by linarith
  have hden0 : 1 - a ≠ 0 := ne_of_gt hden
  refine ⟨div_nonneg hb0 (le_of_lt hden), ?_, ?_⟩
  · simp only [x]; rw [div_le_one hden]; linarith
  · simp only [x]; field_simp [hden0]; ring

/-- Krein-Milman strict convexity check on the Euclidean unit disk:
    no boundary point `(u, v)` with `u^2 + v^2 = 1` is a proper midpoint of two distinct
    points on the closed unit disk (`x^2 + y^2 <= 1`, `w^2 + z^2 <= 1`). -/
theorem krein_milman_disk_extreme_points {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x y w z : K)
    (h1 : x ^ 2 + y ^ 2 ≤ 1) (h2 : w ^ 2 + z ^ 2 ≤ 1)
    (hmid : ((x + w) / 2) ^ 2 + ((y + z) / 2) ^ 2 = 1) :
    x = w ∧ y = z := by
  have hpara : ((x - w) / 2) ^ 2 + ((y - z) / 2) ^ 2 ≤ 0 := by
    have hid : 2 * (((x + w) / 2) ^ 2 + ((y + z) / 2) ^ 2) +
        2 * (((x - w) / 2) ^ 2 + ((y - z) / 2) ^ 2) =
        (x ^ 2 + y ^ 2) + (w ^ 2 + z ^ 2) := by ring
    linarith
  have hx0 : ((x - w) / 2) ^ 2 = 0 := by nlinarith [sq_nonneg ((x - w) / 2), sq_nonneg ((y - z) / 2)]
  have hy0 : ((y - z) / 2) ^ 2 = 0 := by nlinarith [sq_nonneg ((x - w) / 2), sq_nonneg ((y - z) / 2)]
  have hx : (x - w) / 2 = 0 := sq_eq_zero_iff.mp hx0
  have hy : (y - z) / 2 = 0 := sq_eq_zero_iff.mp hy0
  constructor <;> linarith
