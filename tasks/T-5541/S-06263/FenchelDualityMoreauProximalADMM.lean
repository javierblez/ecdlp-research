import Mathlib.Tactic

/-!
# Fenchel Duality, Moreau Envelope, Proximal Operators, KKT, and Douglas-Rachford

Formalizes the quadratic Fenchel-Young inequality, the Moreau envelope and proximal
operator of `x^2 / 2`, firm nonexpansiveness, Douglas-Rachford reflection contraction,
and exact Karush-Kuhn-Tucker (KKT) optimality for constrained quadratic minimization.
-/

/-- Quadratic Fenchel-Young inequality for `f(x) = x^2 / 2` and conjugate `f^*(y) = y^2 / 2`:
    `x * y <= x^2 / 2 + y^2 / 2` with exact gap `(x - y)^2 / 2` and equality iff `x = y`. -/
theorem fenchel_young_quadratic {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x y : K) :
    x * y ≤ x ^ 2 / 2 + y ^ 2 / 2 ∧
    x ^ 2 / 2 + y ^ 2 / 2 - x * y = (x - y) ^ 2 / 2 ∧
    (x * y = x ^ 2 / 2 + y ^ 2 / 2 ↔ x = y) := by
  have hid : x ^ 2 / 2 + y ^ 2 / 2 - x * y = (x - y) ^ 2 / 2 := by ring
  refine ⟨by linarith [sq_nonneg (x - y)], hid, ?_⟩
  constructor
  · intro h
    have hsq : (x - y) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp hsq]
  · intro h; subst h; ring

/-- Moreau envelope and proximal operator of `f(x) = x^2 / 2` with step `lam > 0`:
    `p = v / (1 + lam)` uniquely minimizes `(1/2) * x^2 + (1/(2*lam)) * (x - v)^2`
    with exact value `M(v) = v^2 / (2 * (1 + lam))` and strict quadratic excess! -/
theorem moreau_envelope_quadratic {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (v x lam : K) (hlam : 0 < lam) :
    let p := v / (1 + lam)
    let M := v ^ 2 / (2 * (1 + lam))
    let obj (u : K) := u ^ 2 / 2 + (u - v) ^ 2 / (2 * lam)
    obj p = M ∧
    obj x - M = (1 + lam) * (x - p) ^ 2 / (2 * lam) ∧
    M ≤ obj x := by
  intro p M obj
  have h1l : 0 < 1 + lam := by linarith
  have h1l0 : 1 + lam ≠ 0 := ne_of_gt h1l
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  have hp : obj p = M := by
    simp only [obj, p, M]; field_simp [h1l0, hlam0]; ring
  have hex : obj x - M = (1 + lam) * (x - p) ^ 2 / (2 * lam) := by
    simp only [obj, p, M]; field_simp [h1l0, hlam0]; ring
  refine ⟨hp, hex, ?_⟩
  have hnn : 0 ≤ (1 + lam) * (x - p) ^ 2 / (2 * lam) := by positivity
  linarith

/-- Proximal firm nonexpansiveness for `p(x) = x / (1 + lam)` (`lam > 0`):
    `(p(u) - p(v))^2 <= (u - v) * (p(u) - p(v))` with strict contraction factor `1 / (1 + lam)`. -/
theorem proximal_firmly_nonexpansive {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (u v lam : K) (hlam : 0 < lam) :
    let p (x : K) := x / (1 + lam)
    (p u - p v) ^ 2 ≤ (u - v) * (p u - p v) := by
  intro p
  have h1l : 0 < 1 + lam := by linarith
  have h1l0 : 1 + lam ≠ 0 := ne_of_gt h1l
  have hid : (u - v) * (p u - p v) - (p u - p v) ^ 2 =
      lam * (u - v) ^ 2 / (1 + lam) ^ 2 := by
    simp only [p]; field_simp [h1l0]; ring
  have hnn : 0 ≤ lam * (u - v) ^ 2 / (1 + lam) ^ 2 := by positivity
  linarith

/-- Douglas-Rachford / ADMM reflected resolvent `R(x) = 2 * prox(x) - x`:
    for `prox(x) = x / (1 + lam)` (`lam > 0`), `|R(u) - R(v)| <= |u - v|` with exact
    scaling factor `(1 - lam) / (1 + lam) in (-1, 1)`! -/
theorem douglas_rachford_reflected_contraction {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (u v lam : K) (hlam : 0 < lam) :
    let R (x : K) := 2 * (x / (1 + lam)) - x
    R u - R v = ((1 - lam) / (1 + lam)) * (u - v) ∧
    |(1 - lam) / (1 + lam)| < 1 := by
  intro R
  have h1l : 0 < 1 + lam := by linarith
  have h1l0 : 1 + lam ≠ 0 := ne_of_gt h1l
  refine ⟨by simp only [R]; field_simp [h1l0]; ring, ?_⟩
  rw [abs_lt]
  exact ⟨(lt_div_iff₀ h1l).mpr (by linarith), (div_lt_iff₀ h1l).mpr (by linarith)⟩

/-- Karush-Kuhn-Tucker (KKT) optimality for `min (x - c)^2` subject to `x <= b`:
    optimal primal `x* = min c b`, dual multiplier `mu = 2 * max 0 (c - b) >= 0`,
    exact stationarity `2 * (x* - c) + mu = 0`, and complementary slackness `mu * (x* - b) = 0`. -/
theorem kkt_constrained_quadratic {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (c b : K) :
    let xs := min c b
    let mu := 2 * max 0 (c - b)
    0 ≤ mu ∧ xs ≤ b ∧ 2 * (xs - c) + mu = 0 ∧ mu * (xs - b) = 0 := by
  intro xs mu
  refine ⟨by simp only [mu]; linarith [le_max_left (0 : K) (c - b)],
    min_le_right c b, ?_, ?_⟩
  · rcases le_total c b with hcb | hbc
    · simp only [xs, mu, min_eq_left hcb, max_eq_left (by linarith : c - b ≤ 0)]; ring
    · simp only [xs, mu, min_eq_right hbc, max_eq_right (by linarith : 0 ≤ c - b)]; ring
  · rcases le_total c b with hcb | hbc
    · simp only [xs, mu, min_eq_left hcb, max_eq_left (by linarith : c - b ≤ 0)]; ring
    · simp only [xs, mu, min_eq_right hbc, max_eq_right (by linarith : 0 ≤ c - b)]; ring
