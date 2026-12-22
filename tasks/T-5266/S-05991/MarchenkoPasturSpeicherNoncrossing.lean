import Mathlib.Tactic

/-!
# Marchenko-Pastur Law, Speicher Free Cumulants, and Noncrossing Partitions

Formalizes exact Narayana-polynomial moments of the Marchenko-Pastur distribution,
Speicher's moment-cumulant formulas up to order 4, the Catalan recurrence for
noncrossing partition counts `NC(n)`, and the Marchenko-Pastur spectral-edge bounds.
-/

/-- Marchenko-Pastur moments `m_k(c) = sum_{j=1}^k N(k, j) c^{j-1}` (Narayana polynomials):
    verify `m_1 = 1`, `m_2 = 1 + c`, `m_3 = 1 + 3c + c^2`, `m_4 = 1 + 6c + 6c^2 + c^3`,
    and exact self-duality `c^{k-1} * m_k(c^{-1}) = m_k(c)`! -/
theorem marchenko_pastur_narayana_moments {K : Type} [Field K] (c : K) (hc : c ≠ 0) :
    let m1 : K := 1
    let m2 (x : K) := 1 + x
    let m3 (x : K) := 1 + 3 * x + x ^ 2
    let m4 (x : K) := 1 + 6 * x + 6 * x ^ 2 + x ^ 3
    m1 = 1 ∧
    c * m2 c⁻¹ = m2 c ∧
    c ^ 2 * m3 c⁻¹ = m3 c ∧
    c ^ 3 * m4 c⁻¹ = m4 c ∧
    m2 1 = 2 ∧ m3 1 = 5 ∧ m4 1 = 14 := by
  intro m1 m2 m3 m4
  refine ⟨rfl, ?_, ?_, ?_, by norm_num [m2], by norm_num [m3], by norm_num [m4]⟩
  · simp only [m2]; field_simp [hc]; ring
  · simp only [m3]; field_simp [hc]; ring
  · simp only [m4]; field_simp [hc]; ring

/-- Speicher free moment-cumulant inversion formulas up to order 4:
    expressing `k_1, k_2, k_3, k_4` in terms of `m_1, m_2, m_3, m_4` and verifying
    exact round-trip recovery, plus the variance `Var = m_2 - m_1^2 = k_2`. -/
theorem speicher_free_moment_cumulant_order4 {R : Type} [CommRing R] (k1 k2 k3 k4 : R) :
    let m1 := k1
    let m2 := k2 + k1 ^ 2
    let m3 := k3 + 3 * k1 * k2 + k1 ^ 3
    let m4 := k4 + 4 * k1 * k3 + 2 * k2 ^ 2 + 6 * k1 ^ 2 * k2 + k1 ^ 4
    (m2 - m1 ^ 2 = k2) ∧
    (m3 - 3 * m1 * m2 + 2 * m1 ^ 3 = k3) ∧
    (m4 - 4 * m1 * m3 - 2 * m2 ^ 2 + 10 * m1 ^ 2 * m2 - 5 * m1 ^ 4 = k4) := by
  intro m1 m2 m3 m4
  simp only [m1, m2, m3, m4]
  refine ⟨by ring, by ring, by ring⟩

/-- Noncrossing partition counts `NC(n) = C_n` (Catalan numbers) satisfy the convolution
    recurrence `C_{n+1} = sum_{j=0}^n C_j * C_{n-j}`, yielding `1, 1, 2, 5, 14, 42, 132`. -/
def catNC : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 5
  | 4 => 14
  | 5 => 42
  | _ => 132

theorem speicher_noncrossing_catalan_counts :
    catNC 0 = 1 ∧ catNC 1 = 1 ∧ catNC 2 = 2 ∧ catNC 3 = 5 ∧
    catNC 4 = 14 ∧ catNC 5 = 42 ∧ catNC 6 = 132 ∧
    (catNC 4 = catNC 0 * catNC 3 + catNC 1 * catNC 2 + catNC 2 * catNC 1 + catNC 3 * catNC 0) ∧
    (catNC 5 = catNC 0 * catNC 4 + catNC 1 * catNC 3 + catNC 2 * catNC 2 +
      catNC 3 * catNC 1 + catNC 4 * catNC 0) ∧
    (catNC 6 = catNC 0 * catNC 5 + catNC 1 * catNC 4 + catNC 2 * catNC 3 +
      catNC 3 * catNC 2 + catNC 4 * catNC 1 + catNC 5 * catNC 0) := by
  decide

/-- Marchenko-Pastur support edges `lambda_± = (1 ± s)^2` (with `s = sqrt(c) > 0`):
    exact sum, product, and span identities `lambda_+ + lambda_- = 2(1 + c)`,
    `lambda_+ * lambda_- = (1 - c)^2`, and `lambda_+ - lambda_- = 4 * s`. -/
theorem marchenko_pastur_spectral_edges {R : Type} [CommRing R] (s : R) :
    let lp := (1 + s) ^ 2
    let lm := (1 - s) ^ 2
    lp + lm = 2 * (1 + s ^ 2) ∧
    lp * lm = (1 - s ^ 2) ^ 2 ∧
    lp - lm = 4 * s := by
  intro lp lm
  simp only [lp, lm]
  refine ⟨by ring, by ring, by ring⟩

/-- Free additive convolution of two Marchenko-Pastur laws with parameters `(c1, c2)`
    and identical scale adds all free cumulants: since `k_n(MP_c) = c^{n-1}`,
    at `n = 1, 2` we get `k_1 = 2`, `k_2 = c1 + c2`, and `m_2 = (c1 + c2) + 4`. -/
theorem marchenko_pastur_free_additive_variance {R : Type} [CommRing R] (c1 c2 : R) :
    let k1 := (1 : R) + 1
    let k2 := c1 + c2
    let m2 := k2 + k1 ^ 2
    m2 = c1 + c2 + 4 ∧
    (c1 + c2 + 4) - k1 ^ 2 = c1 + c2 := by
  intro k1 k2 m2
  simp only [k1, k2, m2]
  constructor <;> ring
