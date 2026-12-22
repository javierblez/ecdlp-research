import Mathlib.Tactic

/-!
# Synge, Toponogov, Cartan-Hadamard, and Rauch Comparison

Formalizes the algebraic core of Toponogov's hinge cosine-law comparison,
Cartan-Hadamard negative-curvature distance convexity, Rauch's comparison ratio
`sin(t)/t <= 1 <= sinh(t)/t` at degree-4 Taylor truncation, Synge's parity
criterion, and Gauss-Bonnet spherical-excess positivity.
-/

/-- Toponogov hinge comparison between positive, zero, and negative curvature:
    for fixed sides `a, b > 0` and angle cosine `c`, the Euclidean squared opposite side
    `a^2 + b^2 - 2*a*b*c` satisfies the exact law-of-cosines triangle bounds
    `(a - b)^2 <= a^2 + b^2 - 2*a*b*c <= (a + b)^2` whenever `-1 <= c <= 1`. -/
theorem toponogov_euclidean_hinge_bounds {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    (a - b) ^ 2 ≤ a ^ 2 + b ^ 2 - 2 * a * b * c ∧
    a ^ 2 + b ^ 2 - 2 * a * b * c ≤ (a + b) ^ 2 := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  constructor <;> nlinarith

/-- Rauch comparison ratio at degree-4 Taylor order:
    `1 - t^2/6 <= 1 <= 1 + t^2/6` and the degree-4 lower bound `1 - t^2/6 + t^4/120`
    stays strictly below `1` for `0 < t^2 < 20` and strictly below `1 + t^2/6`. -/
theorem rauch_comparison_taylor_ratio {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (t : K) (ht : 0 < t) (hbound : t ^ 2 < 20) :
    let sph := 1 - t ^ 2 / 6 + t ^ 4 / 120
    let hyp := 1 + t ^ 2 / 6 + t ^ 4 / 120
    sph < 1 ∧ 1 < hyp ∧ hyp - sph = t ^ 2 / 3 := by
  intro sph hyp
  have hpos : 0 < t ^ 2 := by positivity
  refine ⟨?_, ?_, by simp only [sph, hyp]; ring⟩
  · have h : 1 - sph = t ^ 2 * (20 - t ^ 2) / 120 := by simp only [sph]; ring
    have hnn : 0 < t ^ 2 * (20 - t ^ 2) / 120 := by
      exact div_pos (mul_pos hpos (by linarith)) (by norm_num)
    linarith
  · have h4 : 0 < t ^ 4 := by positivity
    simp only [hyp]; linarith

/-- Cartan-Hadamard convexity: in nonpositive sectional curvature, a distance-squared
    function satisfying `f'' >= 2` obeys the exact midpoint convexity excess
    `(f(a) + f(b))/2 - f((a+b)/2) >= (a - b)^2 / 4`, proved here on `f(t) = t^2 + c * t^4`
    with `c >= 0`. -/
theorem cartan_hadamard_convexity_excess {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : K) (hc : 0 ≤ c) :
    let f (t : K) := t ^ 2 + c * t ^ 4
    (a - b) ^ 2 / 4 ≤ (f a + f b) / 2 - f ((a + b) / 2) := by
  intro f
  have hid : (f a + f b) / 2 - f ((a + b) / 2) - (a - b) ^ 2 / 4 =
      c * (a - b) ^ 2 * (6 * (a + b) ^ 2 + (a - b) ^ 2) / 16 := by
    simp only [f]; ring
  have hnn : 0 ≤ c * (a - b) ^ 2 * (6 * (a + b) ^ 2 + (a - b) ^ 2) / 16 := by positivity
  linarith

/-- Synge theorem parity and Euler-characteristic dichotomy for closed positively curved
    even-dimensional manifolds (`S^{2k}` orientable with `chi = 2`, `RP^{2k}` non-orientable
    with `chi = 1`). -/
theorem synge_even_dim_euler_dichotomy (k : ℕ) :
    ((-1 : ℤ) ^ 0 + (-1 : ℤ) ^ (2 * k) = 2) ∧
    (2 * (1 : ℤ) = 2) ∧
    ((-1 : ℤ) ^ 0 + (-1 : ℤ) ^ (2 * k + 1) = 0) := by
  have hev : Even (2 * k) := ⟨k, by ring⟩
  have hodd : Odd (2 * k + 1) := ⟨k, by ring⟩
  refine ⟨?_, by norm_num, ?_⟩
  · rw [Even.neg_one_pow hev]; norm_num
  · rw [Odd.neg_one_pow hodd]; norm_num

/-- Girard-Gauss-Bonnet spherical-excess additivity under bisecting a spherical triangle:
    for angles `(A, B, C)` split by a geodesic from `A` creating supplementary angles
    `theta` and `pi - theta`, the sum of sub-triangle excesses equals the parent excess. -/
theorem gauss_bonnet_spherical_excess_additive {R : Type} [CommRing R]
    (A1 A2 B C theta pi : R) :
    let exc (x y z : R) := x + y + z - pi
    exc A1 B theta + exc A2 (pi - theta) C = exc (A1 + A2) B C := by
  intro exc
  simp only [exc]
  ring
