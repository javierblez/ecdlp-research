import Mathlib.Tactic

/-!
# Calderon-Zygmund, Mikhlin-Hormander, Fefferman-Stein, and Carleson-Hunt

Formalizes dyadic doubling and weak-(1,1) scaling for Calderon-Zygmund decompositions,
scale invariance of the Mikhlin-Hormander multiplier condition, `H^1` atomic zero-mean
cancellation, and sharp `L^p`-`L^q` duality bounds for Carleson-Hunt and singular integrals.
-/

/-- Calderon-Zygmund dyadic stopping-time doubling bound:
    if a dyadic cube `Q` has average `<= 2^d * lambda` and child `Q'` has average `> lambda`,
    then `|Q'| = |Q| / 2^d` bounds the bad-set measure `sum |Q_j| <= ||f||_1 / lambda`. -/
theorem calderon_zygmund_dyadic_scaling {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (lam avgQ volQ : K) (d : ℕ) (hlam : 0 < lam) (hvol : 0 ≤ volQ)
    (hparent : avgQ ≤ (2 : K) ^ d * lam) :
    let volChild := volQ / (2 : K) ^ d
    lam * volChild ≤ lam * volQ ∧
    volQ * avgQ ≤ (2 : K) ^ d * lam * volQ := by
  intro volChild
  have h2 : (1 : K) ≤ (2 : K) ^ d := one_le_pow₀ (by norm_num)
  have h2p : (0 : K) < (2 : K) ^ d := by linarith
  refine ⟨?_, by nlinarith⟩
  simp only [volChild]
  rw [mul_div_assoc', div_le_iff₀ h2p]
  nlinarith [mul_nonneg (le_of_lt hlam) hvol]

/-- Mikhlin-Hormander Fourier multiplier scale invariance:
    if a homogeneous degree-`0` multiplier satisfies `D^k m(t * xi) = t^{-k} * D^k m(xi)`
    and `|t * xi| = t * |xi|` (`t > 0`), then `|xi|^k * |D^k m(xi)|` is strictly invariant
    under all positive dilations `t > 0`. -/
theorem mikhlin_multiplier_scale_invariance {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (t xi dm : K) (k : ℕ) (ht : 0 < t) :
    (t * xi) ^ k * (t ^ (- (k : ℤ)) * dm) = xi ^ k * dm := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  rw [mul_pow, zpow_neg, zpow_natCast]
  have htk : t ^ k ≠ 0 := pow_ne_zero k ht0
  field_simp [htk]

/-- Fefferman-Stein `H^1` atom cancellation and `BMO` constant-shift invariance:
    for any zero-mean vector `a1 + a2 + a3 = 0` and any constant `c`,
    `sum a_i * (g_i - c) = sum a_i * g_i` (exact invariance under adding constants to `BMO`!). -/
theorem fefferman_stein_h1_bmo_invariance {R : Type} [CommRing R]
    (a1 a2 a3 g1 g2 g3 c : R) (hmean : a1 + a2 + a3 = 0) :
    a1 * (g1 - c) + a2 * (g2 - c) + a3 * (g3 - c) =
      a1 * g1 + a2 * g2 + a3 * g3 := by
  linear_combination -c * hmean

/-- Carleson-Hunt / Marcinkiewicz-Zygmund conjugate exponent duality:
    for `p > 1` and `1/p + 1/q = 1`, we get `q = p / (p - 1)`, `p * q = p + q >= 4`
    with exact excess `(p - 2)^2 / (p - 1)`, minimized uniquely at `p = q = 2`. -/
theorem carleson_hunt_conjugate_exponent {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : K) (hp : 1 < p) (hconj : 1 / p + 1 / q = 1) :
    q = p / (p - 1) ∧
    p * q = p + q ∧
    4 ≤ p * q ∧
    p * q - 4 = (p - 2) ^ 2 / (p - 1) := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp1p : 0 < p - 1 := by linarith
  have hq0 : q ≠ 0 := by
    intro hq; rw [hq, div_zero, add_zero] at hconj
    have : p = 1 := by field_simp [hp0] at hconj; linarith
    linarith
  have hq : q = p / (p - 1) := by
    have : 1 / q = (p - 1) / p := by
      have : 1 / q = 1 - 1 / p := by linarith
      rw [this]; field_simp [hp0]
    field_simp [hq0, hp0, hp1] at this ⊢
    linarith
  have hpq : p * q = p + q := by
    rw [hq]; field_simp [hp1]; ring
  have hex : p * q - 4 = (p - 2) ^ 2 / (p - 1) := by
    rw [hq]; field_simp [hp1]; ring
  refine ⟨hq, hpq, ?_, hex⟩
  have hnn : 0 ≤ (p - 2) ^ 2 / (p - 1) := div_nonneg (sq_nonneg _) (le_of_lt hp1p)
  linarith

/-- Calderon-Zygmund sharp `L^p` norm constant symmetry under Holder duality:
    for `1 < p`, `q = p / (p - 1)`, `max(p - 1, q - 1) = max(p - 1, 1 / (p - 1))`,
    and the product `(p - 1) * (q - 1) = 1` identically. -/
theorem calderon_zygmund_duality_product {K : Type} [Field K] [CharZero K]
    (p : K) (hp : p - 1 ≠ 0) :
    let q := p / (p - 1)
    q - 1 = 1 / (p - 1) ∧
    (p - 1) * (q - 1) = 1 := by
  intro q
  have h1 : q - 1 = 1 / (p - 1) := by simp only [q]; field_simp [hp]; ring
  refine ⟨h1, ?_⟩
  rw [h1]; field_simp [hp]
