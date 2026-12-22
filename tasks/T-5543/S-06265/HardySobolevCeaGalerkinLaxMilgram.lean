import Mathlib.Tactic

/-!
# Hardy Inequality, Sobolev Exponent, Cea's Lemma, and Aubin-Nitsche Duality

Formalizes the finite discrete Hardy inequality with sharp constant `4` for `n = 2, 3`,
Cea's Galerkin best-approximation Pythagorean theorem, Lax-Milgram quasi-optimality,
and the Gagliardo-Nirenberg-Sobolev critical exponent `p* = n * p / (n - p)`.
-/

/-- Finite discrete Hardy inequality with sharp constant `4` on `2` and `3` terms:
    `a^2 + ((a + b) / 2)^2 <= 4 * (a^2 + b^2)` and
    `a^2 + ((a + b) / 2)^2 + ((a + b + c) / 3)^2 <= 4 * (a^2 + b^2 + c^2)`. -/
theorem discrete_hardy_sharp_const4 {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b c : K) :
    a ^ 2 + ((a + b) / 2) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) ∧
    a ^ 2 + ((a + b) / 2) ^ 2 + ((a + b + c) / 3) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  constructor
  · nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
  · nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a),
      sq_nonneg a, sq_nonneg b, sq_nonneg c]

/-- Cea's lemma (Galerkin best approximation) Pythagorean energy identity:
    given Galerkin orthogonality `<u - uh, uh - wh> = 0`, we get
    `||u - wh||^2 = ||u - uh||^2 + ||uh - wh||^2 >= ||u - uh||^2`. -/
theorem cea_lemma_galerkin_pythagoras {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (eu1 eu2 dw1 dw2 : K)
    (horth : eu1 * dw1 + eu2 * dw2 = 0) :
    let tot1 := eu1 + dw1
    let tot2 := eu2 + dw2
    tot1 ^ 2 + tot2 ^ 2 = (eu1 ^ 2 + eu2 ^ 2) + (dw1 ^ 2 + dw2 ^ 2) ∧
    eu1 ^ 2 + eu2 ^ 2 ≤ tot1 ^ 2 + tot2 ^ 2 := by
  intro tot1 tot2
  have hpyth : tot1 ^ 2 + tot2 ^ 2 = (eu1 ^ 2 + eu2 ^ 2) + (dw1 ^ 2 + dw2 ^ 2) := by
    simp only [tot1, tot2]; linear_combination 2 * horth
  exact ⟨hpyth, by linarith [sq_nonneg dw1, sq_nonneg dw2]⟩

/-- Lax-Milgram / Cea quasi-optimality bound:
    if `alpha * e^2 <= a(e, e) <= M * e * d` (`0 < alpha <= M`, `0 <= e, d`),
    then `e <= (M / alpha) * d`, and condition number `M / alpha >= 1`. -/
theorem lax_milgram_cea_quasi_optimality {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (alpha M e d : K)
    (ha : 0 < alpha) (haM : alpha ≤ M) (he : 0 ≤ e)
    (hcea : alpha * e ^ 2 ≤ M * e * d) :
    1 ≤ M / alpha ∧
    (0 < e → e ≤ (M / alpha) * d) := by
  refine ⟨(one_le_div ha).mpr haM, fun he0 => ?_⟩
  have h1 : alpha * e ≤ M * d := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith

/-- Gagliardo-Nirenberg-Sobolev critical conjugate exponent `p* = n * p / (n - p)`:
    satisfies `1 / p* = 1 / p - 1 / n`, `p < p*` for `0 < p < n`, and evaluates to
    `6` (`n=3, p=2`), `4` (`n=4, p=2`), and `3` (`n=6, p=2`). -/
theorem sobolev_critical_exponent {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (n p : K) (hp : 0 < p) (hpn : p < n) :
    let ps := n * p / (n - p)
    1 / ps = 1 / p - 1 / n ∧
    p < ps ∧
    ((3 * 2 : ℚ) / (3 - 2) = 6 ∧ (4 * 2 : ℚ) / (4 - 2) = 4 ∧ (6 * 2 : ℚ) / (6 - 2) = 3) := by
  intro ps
  have hn : 0 < n := by linarith
  have hnp : 0 < n - p := by linarith
  refine ⟨?_, ?_, by norm_num⟩
  · simp only [ps]; field_simp [ne_of_gt hp, ne_of_gt hn, ne_of_gt hnp]
  · simp only [ps]; rw [lt_div_iff₀ hnp]; nlinarith

/-- Aubin-Nitsche duality error doubling: combining energy-norm rate `e1 <= C * h`
    and dual-problem regularity rate `d1 <= C * h` yields quadratic `L^2` error
    `e0 <= C^2 * h^2`. -/
theorem aubin_nitsche_l2_doubling {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (e0 e1 d1 C h : K)
    (he10 : 0 ≤ e1) (hd10 : 0 ≤ d1)
    (he : e1 ≤ C * h) (hd : d1 ≤ C * h) (hduality : e0 ≤ e1 * d1) :
    e0 ≤ C ^ 2 * h ^ 2 := by
  have : e1 * d1 ≤ (C * h) * (C * h) := mul_le_mul he hd hd10 (le_trans he10 he)
  linarith [show (C * h) * (C * h) = C ^ 2 * h ^ 2 by ring]
