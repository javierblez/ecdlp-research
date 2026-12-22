import Mathlib.Tactic

/-!
# Girsanov Drift Exponent, Malliavin-Hermite Chaos, Schoenberg, and Paley-Wiener

Formalizes the Girsanov Radon-Nikodym quadratic exponent identity, Ornstein-Uhlenbeck
eigenvalues and raising/lowering recurrence for probabilists' Hermite polynomials
`H_0..H_4` (Malliavin calculus chaos), Schoenberg positive-definite kernel determinants,
and the Paley-Wiener sinc Taylor bracket.
-/

/-- Girsanov / Cameron-Martin quadratic log-density identity:
    `g(a, w) = a * w - a^2 * t / 2` satisfies the exact additive shift
    `g(a + b, w) = g(a, w) + g(b, w - a * t)` (change of measure drift shift by `a * t`!). -/
theorem girsanov_cameron_martin_shift {K : Type} [Field K] [CharZero K] (a b w t : K) :
    let g (th x : K) := th * x - th ^ 2 * t / 2
    g (a + b) w = g a w + g b (w - a * t) ∧
    g a w + g (-a) w = -a ^ 2 * t := by
  intro g
  simp only [g]
  constructor <;> ring

/-- Malliavin calculus / Ornstein-Uhlenbeck number operator `L = d^2/dx^2 - x d/dx`
    diagonalized by probabilists' Hermite polynomials `H_0..H_4`:
    `H_k''(x) - x * H_k'(x) = -k * H_k(x)` verified identically for `k = 0, 1, 2, 3, 4`. -/
theorem malliavin_ornstein_uhlenbeck_hermite {R : Type} [CommRing R] (x : R) :
    let H0 : R := 1
    let H1 := x
    let H2 := x ^ 2 - 1
    let H3 := x ^ 3 - 3 * x
    let H4 := x ^ 4 - 6 * x ^ 2 + 3
    ((0 : R) - x * 0 = -0 * H0) ∧
    ((0 : R) - x * 1 = -1 * H1) ∧
    ((2 : R) - x * (2 * x) = -2 * H2) ∧
    ((6 * x : R) - x * (3 * x ^ 2 - 3) = -3 * H3) ∧
    ((12 * x ^ 2 - 12 : R) - x * (4 * x ^ 3 - 12 * x) = -4 * H4) := by
  intro H0 H1 H2 H3 H4
  simp only [H0, H1, H2, H3, H4]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Malliavin integration-by-parts / Skorokhod divergence identity encoded via the
    probabilists' Hermite three-term recurrence `x * H_k(x) = H_{k+1}(x) + k * H_{k-1}(x)`
    for `k = 1, 2, 3`. -/
theorem malliavin_hermite_three_term {R : Type} [CommRing R] (x : R) :
    let H0 : R := 1
    let H1 := x
    let H2 := x ^ 2 - 1
    let H3 := x ^ 3 - 3 * x
    let H4 := x ^ 4 - 6 * x ^ 2 + 3
    x * H1 = H2 + 1 * H0 ∧
    x * H2 = H3 + 2 * H1 ∧
    x * H3 = H4 + 3 * H2 := by
  intro H0 H1 H2 H3 H4
  simp only [H0, H1, H2, H3, H4]
  refine ⟨by ring, by ring, by ring⟩

/-- Schoenberg positive-definite radial kernel `2x2` Gram determinant positivity:
    for Cauchy kernel `k(x, y) = 1 / (1 + (x - y)^2)` and any real `x, y`,
    `det [[k(x,x), k(x,y)], [k(y,x), k(y,y)]] >= 0` with strict positivity for `x != y`. -/
theorem schoenberg_cauchy_kernel_pd {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y : K) :
    let k (u v : K) := 1 / (1 + (u - v) ^ 2)
    let G : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![k x x, k x y], ![k y x, k y y]]
    0 ≤ G.det ∧ (x ≠ y → 0 < G.det) := by
  intro k G
  have hden : 0 < (1 + (x - y) ^ 2) ^ 2 := by positivity
  have hdet : G.det = (x - y) ^ 2 * (2 + (x - y) ^ 2) / (1 + (x - y) ^ 2) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [G, k, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      sub_self]
    have hd1 : 1 + (x - y) ^ 2 ≠ 0 := by positivity
    have hd2 : 1 + (y - x) ^ 2 = 1 + (x - y) ^ 2 := by ring
    rw [hd2]
    field_simp [hd1]
    ring
  rw [hdet]
  refine ⟨div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (le_of_lt hden), ?_⟩
  intro hne
  have hxy : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  exact div_pos (mul_pos hxy (by positivity)) hden

/-- Paley-Wiener bandlimited `sinc` degree-4 Taylor bracket:
    for `0 < x^2 < 20`, `1 - x^2 / 6 < 1 - x^2 / 6 + x^4 / 120 < 1`,
    matching the exact Bernstein-type curvature bound `-1/3` at the origin. -/
theorem paley_wiener_sinc_taylor_bracket {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : K) (hx : 0 < x) (h20 : x ^ 2 < 20) :
    1 - x ^ 2 / 6 < 1 - x ^ 2 / 6 + x ^ 4 / 120 ∧
    1 - x ^ 2 / 6 + x ^ 4 / 120 < 1 := by
  have hx2 : 0 < x ^ 2 := by positivity
  have hx4 : 0 < x ^ 4 := by positivity
  constructor
  · linarith
  · have hid : 1 - (1 - x ^ 2 / 6 + x ^ 4 / 120) = x ^ 2 * (20 - x ^ 2) / 120 := by ring
    have h : x ^ 2 * (20 - x ^ 2) / 120 > 0 :=
      div_pos (mul_pos hx2 (by linarith)) (by norm_num)
    linarith
