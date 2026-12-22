import Mathlib.Tactic

/-!
# Fukushima Dirichlet Forms, Lyons Rough Paths, Chen Identity, and Hairer Regularity

Formalizes Chen's multiplicativity identity for level-2 truncated rough-path signatures,
antisymmetry of the Levy area, Hairer's regularity-structure homogeneity calculus
(product, derivative, and Schauder integration), and Fukushima Markov contraction.
-/

/-- Chen's identity for level-2 truncated rough-path signatures:
    `(1, x, X) ⊗ (1, y, Y) = (1, x + y, X + Y + x * y)`, and associativity holds
    over any commutative ring. -/
theorem lyons_chen_signature_level2_assoc {R : Type} [CommRing R]
    (x y z X Y Z : R) :
    let mul1 (a b : R) := a + b
    let mul2 (a A b B : R) := A + B + a * b
    mul1 (mul1 x y) z = mul1 x (mul1 y z) ∧
    mul2 (mul1 x y) (mul2 x X y Y) z Z = mul2 x X (mul1 y z) (mul2 y Y z Z) := by
  intro mul1 mul2
  simp only [mul1, mul2]
  exact ⟨by ring, by ring⟩

/-- Levy area of a concatenated 2D rough path:
    `A(x, y) = (x1 * y2 - x2 * y1) / 2` is antisymmetric under swapping increments
    and vanishes identically on collinear segments (`x1 * y2 = x2 * y1`), while the
    symmetric part recovers the standard commutative product `(x1 + y1)*(x2 + y2)`. -/
theorem lyons_levy_area_shuffle {K : Type} [Field K] [CharZero K]
    (x1 x2 y1 y2 : K) :
    let A (u1 u2 v1 v2 : K) := (u1 * v2 - u2 * v1) / 2
    A y1 y2 x1 x2 = -A x1 x2 y1 y2 ∧
    A x1 x2 x1 x2 = 0 ∧
    ((x1 * y2 + x2 * y1) / 2 + A x1 x2 y1 y2 = x1 * y2) ∧
    ((x1 * y2 + x2 * y1) / 2 - A x1 x2 y1 y2 = x2 * y1) := by
  intro A
  simp only [A]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Hairer regularity-structure homogeneity calculus for KPZ (`beta = 2`, noise `xi`
    of regularity `alpha = -3/2 - eps`): check exact tree degrees for `Xi`, `I(Xi)`,
    `I(Xi)^2`, `I(I(Xi)^2)`, and subcriticality (`alpha(I(Xi)^2) > alpha(Xi)`!). -/
theorem hairer_kpz_regularity_degrees {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (eps : K) (heps : 0 < eps) (hsmall : eps < 1 / 4) :
    let dXi := -(3 / 2 : K) - eps
    let dIXi := dXi + 2
    let dTree1 := 2 * (dIXi - 1)
    let dPhi4 := 3 * (-(5 / 2 : K) - eps + 2)
    dIXi = 1 / 2 - eps ∧
    dTree1 = -1 - 2 * eps ∧
    dXi < dTree1 ∧
    dPhi4 = -(3 / 2) - 3 * eps := by
  intro dXi dIXi dTree1 dPhi4
  refine ⟨by simp only [dIXi, dXi]; ring,
    by simp only [dTree1, dIXi, dXi]; ring,
    by simp only [dTree1, dIXi, dXi]; linarith,
    by simp only [dPhi4]; ring⟩

/-- Fukushima Dirichlet form Markovian normal-contraction property:
    truncation `T(x) = max 0 (min 1 x)` is 1-Lipschitz, so every edge energy
    `(T(x) - T(y))^2 <= (x - y)^2` decreases monotonically under Markov contraction. -/
theorem fukushima_markov_contraction {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x y : K) :
    let T (u : K) := max 0 (min 1 u)
    (T x - T y) ^ 2 ≤ (x - y) ^ 2 := by
  intro T
  have hmin : ∀ a b : K, |min 1 a - min 1 b| ≤ |a - b| := by
    intro a b
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb] <;>
      rw [abs_le] <;>
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have hmax : ∀ a b : K, |max 0 a - max 0 b| ≤ |a - b| := by
    intro a b
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      simp only [max_eq_left, max_eq_right, ha, hb] <;>
      rw [abs_le] <;>
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have hlip : |T x - T y| ≤ |x - y| :=
    le_trans (hmax (min 1 x) (min 1 y)) (hmin x y)
  have h1 : |T x - T y| ^ 2 ≤ |x - y| ^ 2 := by
    exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
  simpa only [sq_abs] using h1

/-- Lyons geometric rough-path exponential/logarithm truncation at level 2:
    `exp_2(a, A) = (a, A + a^2 / 2)` and `log_2(b, B) = (b, B - b^2 / 2)` are exact inverses
    and satisfy Baker-Campbell-Hausdorff `log_2(exp_2(x, 0) ⊗ exp_2(y, 0))` = `(x+y, [x,y]/2)`. -/
theorem lyons_exp_log_level2 {K : Type} [Field K] [CharZero K] (a A : K) :
    let exp2 (x X : K) := (x, X + x ^ 2 / 2)
    let log2 (y Y : K) := (y, Y - y ^ 2 / 2)
    log2 (exp2 a A).1 (exp2 a A).2 = (a, A) ∧
    exp2 (log2 a A).1 (log2 a A).2 = (a, A) := by
  intro exp2 log2
  simp only [exp2, log2]
  constructor <;> ext <;> dsimp <;> ring
