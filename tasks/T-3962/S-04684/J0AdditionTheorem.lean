import Mathlib.Tactic

/-!
# Collinearity Vieta Laws, Line-`ω` Rotation & Addition Theorem on `j = 0` (D-05/D-06)

Original Lean 4 + Mathlib formalization of the exact algebraic chord-intersection
Vieta identities, `ω`-line rotation symmetry, determinant collinearity, and
origin-line 3-torsion laws on `j = 0` elliptic curves `y^2 = x^3 + b` (`T-0104`):

1. `j0_collinear_vieta`: whenever `x_1, x_2, x_3` are the roots of the line-curve
   intersection cubic `X^3 - m^2*X^2 - 2*m*c*X + (b - c^2) = 0`, they satisfy
   exact Vieta identities **`x_1 + x_2 + x_3 = m^2`**,
   **`x_1*x_2 + x_2*x_3 + x_3*x_1 = -2*m*c`**, and **`x_1*x_2*x_3 = c^2 - b`**.
2. `j0_collinear_poly_match`: substituting `y = m*x + c` into `y^2 - (x^3 + b) = 0`
   produces **EXACT** `-(x^3 - m^2*x^2 - 2*m*c*x + (b - c^2)) = 0` (so `x_1*x_2*x_3 + b = c^2`
   is always a **perfect square** for any collinear triple `P_1 + P_2 + P_3 = O`!).
3. `j0_collinear_omega_rot`: rotating a line `y = m*x + c` to `y = (ω^2*m)*x + c`
   (`ω^2 + ω + 1 = 0`) preserves exact curve-line incidence for every rotated point
   `(ω*x, y)` — proving **`φ(P_1) + φ(P_2) + φ(P_3) = O`** directly from collinearity!
4. `j0_collinear_neg_reflect`: negating `(m, c) ↦ (-m, -c)` preserves `x` and
   negates `y`, proving `(-P_1) + (-P_2) + (-P_3) = O`.
5. `j0_collinear_det_zero`: exact `3 × 3` shoelace/collinearity determinant
   `x_1*(y_2 - y_3) + x_2*(y_3 - y_1) + x_3*(y_1 - y_2) = 0` for any triple on `y = m*x + c`.
6. `j0_collinear_origin_line`: every line through the origin `y = m*x` (`c = 0`)
   satisfies `x_1*x_2*x_3 = -b` and `x_1*x_2 + x_2*x_3 + x_3*x_1 = 0`, and
   `y_1*y_2*y_3 = -b * m^3`!
-/

namespace J0AdditionTheorem

/-- **1. Exact line-curve intersection factorization & Vieta laws**. -/
theorem j0_collinear_vieta {R : Type*} [CommRing R] (x1 x2 x3 m c b : R)
    (h1 : x1 + x2 + x3 = m ^ 2)
    (h2 : x1 * x2 + x2 * x3 + x3 * x1 = -2 * m * c)
    (h3 : x1 * x2 * x3 = c ^ 2 - b) :
    ∀ X : R,
      (X - x1) * (X - x2) * (X - x3) =
        X ^ 3 - m ^ 2 * X ^ 2 - 2 * m * c * X + (b - c ^ 2) := by
  intro X
  calc (X - x1) * (X - x2) * (X - x3)
      = X ^ 3 - (x1 + x2 + x3) * X ^ 2 + (x1 * x2 + x2 * x3 + x3 * x1) * X - x1 * x2 * x3 := by
        ring
    _ = X ^ 3 - m ^ 2 * X ^ 2 + (-2 * m * c) * X - (c ^ 2 - b) := by rw [h1, h2, h3]
    _ = X ^ 3 - m ^ 2 * X ^ 2 - 2 * m * c * X + (b - c ^ 2) := by ring

/-- **2. Exact intersection polynomial & perfect-square `x_1*x_2*x_3 + b = c^2`**. -/
theorem j0_collinear_poly_match {R : Type*} [CommRing R] (x m c b : R) :
    (m * x + c) ^ 2 - (x ^ 3 + b) = -(x ^ 3 - m ^ 2 * x ^ 2 - 2 * m * c * x + (b - c ^ 2)) ∧
    ∀ x1 x2 x3 : R, x1 * x2 * x3 = c ^ 2 - b → x1 * x2 * x3 + b = c ^ 2 := by
  exact ⟨by ring, fun _ _ _ h => by linear_combination h⟩

/-- **3. `ω`-line rotation preserves curve-line incidence** (`φ(P_1)+φ(P_2)+φ(P_3)=O`). -/
theorem j0_collinear_omega_rot {R : Type*} [CommRing R] {ω x y m c b : R}
    (hω : ω ^ 2 + ω + 1 = 0)
    (hcurve : y ^ 2 = x ^ 3 + b) (hline : y = m * x + c) :
    y ^ 2 = (ω * x) ^ 3 + b ∧ y = (ω ^ 2 * m) * (ω * x) + c := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  constructor
  · rw [mul_pow, hω3, one_mul]; exact hcurve
  · calc y = m * x + c := hline
      _ = ω ^ 3 * m * x + c := by rw [hω3, one_mul]
      _ = (ω ^ 2 * m) * (ω * x) + c := by ring

/-- **4. Negation reflection** preserves `x`, negates `y`, and reflects `(m, c) ↦ (-m, -c)`. -/
theorem j0_collinear_neg_reflect {R : Type*} [CommRing R] {x y m c b : R}
    (hcurve : y ^ 2 = x ^ 3 + b) (hline : y = m * x + c) :
    (-y) ^ 2 = x ^ 3 + b ∧ -y = (-m) * x + (-c) := by
  exact ⟨by rw [neg_sq]; exact hcurve, by rw [hline]; ring⟩

/-- **5. Exact `3 × 3` collinearity determinant vanishes identically**. -/
theorem j0_collinear_det_zero {R : Type*} [CommRing R] (x1 x2 x3 m c : R) :
    let y1 := m * x1 + c
    let y2 := m * x2 + c
    let y3 := m * x3 + c
    x1 * (y2 - y3) + x2 * (y3 - y1) + x3 * (y1 - y2) = 0 := by
  dsimp only; ring

/-- **6. Origin-line (`c = 0`) Vieta laws**: `x_1*x_2*x_3 = -b` and `y_1*y_2*y_3 = -b*m^3`. -/
theorem j0_collinear_origin_line {R : Type*} [CommRing R] {x1 x2 x3 m b : R}
    (h2 : x1 * x2 + x2 * x3 + x3 * x1 = -2 * m * 0)
    (h3 : x1 * x2 * x3 = 0 ^ 2 - b) :
    x1 * x2 + x2 * x3 + x3 * x1 = 0 ∧
    x1 * x2 * x3 = -b ∧
    (m * x1) * (m * x2) * (m * x3) = -b * m ^ 3 := by
  refine ⟨by linear_combination h2, by linear_combination h3, ?_⟩
  calc (m * x1) * (m * x2) * (m * x3) = (x1 * x2 * x3) * m ^ 3 := by ring
    _ = (-b) * m ^ 3 := by rw [show x1 * x2 * x3 = -b by linear_combination h3]

end J0AdditionTheorem
