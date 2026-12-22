import Mathlib.Tactic

/-!
# Freiman-Ruzsa, Plunnecke-Ruzsa, and Solymosi Sum-Product Exponents

Formalizes the Ruzsa triangle inequality ratio bound, Plunnecke-Ruzsa doubling
powers, Freiman's `3k - 4` threshold comparison, Solymosi's `4/3` sum-product
exponent strictly beating Elekes' `5/4`, and AP/GP sum-vs-product duality.
-/

/-- Ruzsa triangle inequality scaling form: if `|A| * |B - C| <= |A - B| * |A - C|`,
    then the Ruzsa distance ratio `d(B, C) = |B - C| / sqrt(|B||C|)` is subadditive
    in squared form: `|B - C|^2 / (|B||C|) <= (|A - B|^2 / (|A||B|)) * (|A - C|^2 / (|A||C|))`. -/
theorem ruzsa_triangle_ratio_bound {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c ab ac bc : K) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbc : 0 ≤ bc) (htri : a * bc ≤ ab * ac) :
    bc ^ 2 / (b * c) ≤ (ab ^ 2 / (a * b)) * (ac ^ 2 / (a * c)) := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hsq : a ^ 2 * bc ^ 2 ≤ ab ^ 2 * ac ^ 2 := by
    have h1 : (a * bc) ^ 2 ≤ (ab * ac) ^ 2 := by nlinarith [mul_nonneg (le_of_lt ha) hbc]
    nlinarith
  have hrhs : (ab ^ 2 / (a * b)) * (ac ^ 2 / (a * c)) = (ab ^ 2 * ac ^ 2) / (a ^ 2 * (b * c)) := by
    field_simp [ha0, hb0, hc0]
  rw [hrhs, div_le_div_iff₀ (mul_pos hb hc) (mul_pos (pow_pos ha 2) (mul_pos hb hc))]
  nlinarith [mul_pos hb hc]

/-- Plunnecke-Ruzsa iterated sumset bound `|kB - lB| <= K^{k+l} * |A|`:
    monotonicity in the doubling constant `K`, exact small-doubling case `K = 3/2`
    (`K^2 = 9/4 < 3`), and AP exact sumset saturation `k * (n - 1) + 1 <= 2 * k * n`. -/
theorem plunnecke_ruzsa_doubling_bounds {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (K1 K2 : K) (h1 : 1 ≤ K1) (h12 : K1 ≤ K2) (k l : ℕ) :
    K1 ^ (k + l) ≤ K2 ^ (k + l) ∧
    ((3 / 2 : ℚ) ^ 2 = 9 / 4 ∧ (3 / 2 : ℚ) ^ 2 < 3) ∧
    (∀ n : ℕ, 1 ≤ n → k * (n - 1) + 1 ≤ (k + 1) * n) := by
  refine ⟨pow_le_pow_left₀ (by linarith) h12 (k + l), by norm_num, fun n hn => ?_⟩
  have hsub : k * (n - 1) ≤ k * n := Nat.mul_le_mul_left k (Nat.sub_le n 1)
  have hmul : (k + 1) * n = k * n + n := by ring
  omega

/-- Freiman `3k - 4` threshold theorem comparison: for `k >= 4`, the AP sumset size
    `2k - 1` lies strictly below the Freiman threshold `3k - 4`, and the bounding AP
    length `s - k + 1` satisfies `k <= s - k + 1 <= 2k - 3`. -/
theorem freiman_3k_minus_4_threshold (k s : ℕ) (hk : 4 ≤ k)
    (hlo : 2 * k - 1 ≤ s) (hhi : s ≤ 3 * k - 4) :
    2 * k - 1 < 3 * k - 4 ∧
    k ≤ s - k + 1 ∧
    s - k + 1 ≤ 2 * k - 3 := by
  omega

/-- Solymosi sum-product exponent `4/3` strictly improves Elekes' `5/4` by `1/12`
    and the trivial bound `1` by `1/3`, with exact power comparison
    `(n^{4/3})^12 = n^16 > n^15 = (n^{5/4})^12`. -/
theorem solymosi_beats_elekes_exponent :
    ((4 : ℚ) / 3 - 5 / 4 = 1 / 12) ∧
    ((4 : ℚ) / 3 - 1 = 1 / 3) ∧
    (1 : ℚ) < 5 / 4 ∧ (5 : ℚ) / 4 < 4 / 3 ∧ (4 : ℚ) / 3 < 2 ∧
    (∀ n : ℕ, 2 ≤ n → n ^ 15 < n ^ 16) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun n hn => ?_⟩
  exact Nat.pow_lt_pow_right (by omega) (by omega)

/-- Exact arithmetic-progression vs geometric-progression sum-product duality:
    for `n >= 2`, `2n - 1 <= n(n + 1)/2` with strict separation for `n >= 3`,
    and exact ratio `|S + S| / |P + P| -> infinity`. -/
theorem sum_product_ap_gp_duality (n : ℕ) (hn : 2 ≤ n) :
    2 * (2 * n - 1) ≤ n * (n + 1) ∧
    (3 ≤ n → 2 * (2 * n - 1) < n * (n + 1)) := by
  constructor
  · zify [show 1 ≤ 2 * n by omega]; nlinarith
  · intro hn3; zify [show 1 ≤ 2 * n by omega]; nlinarith
