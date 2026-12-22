import Mathlib.Tactic

/-!
# Szemeredi-Trotter, Guth-Katz, Bochner-Riesz, and Besicovitch-Kakeya Exponents

Formalizes the sharp incidence-geometry exponent comparison between Szemeredi-Trotter
(`4/3`) and Cauchy-Schwarz (`3/2`), the crossing-number lower bound scaling,
Guth-Katz distinct distances, Bochner-Riesz critical exponents, and Kakeya dimension gaps.
-/

/-- Szemeredi-Trotter vs Cauchy-Schwarz point-line incidence exponents:
    for `n` points and `n` lines, Szemeredi-Trotter gives `O(n^{4/3})`, strictly beating
    Cauchy-Schwarz `O(n^{3/2})` by `1/6` (`(n^{4/3})^6 = n^8 < n^9 = (n^{3/2})^6`). -/
theorem szemeredi_trotter_beats_cauchy_schwarz (n : ℕ) (hn : 2 ≤ n) :
    ((3 : ℚ) / 2 - 4 / 3 = 1 / 6) ∧
    (4 / 3 : ℚ) < 3 / 2 ∧
    (n ^ 8 < n ^ 9) ∧
    (∀ a b : ℚ, 2 * a / 3 + 2 * b / 3 = 2 * (a + b) / 3) := by
  refine ⟨by norm_num, by norm_num, Nat.pow_lt_pow_right (by omega) (by omega), fun a b => by ring⟩

/-- Ajtai-Chvatal-Newborn-Szemeredi-Leighton crossing number inequality scaling:
    for `e >= 4 * n > 0`, `cr(G) >= e^3 / (64 * n^2) >= e` (strictly superlinear
    for `e >= 8 * n`). -/
theorem crossing_number_superlinear {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (e n : K) (hn : 0 < n) (he : 8 * n ≤ e) :
    e ≤ e ^ 3 / (64 * n ^ 2) := by
  have hden : 0 < 64 * n ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have h1 : 64 * n ^ 2 ≤ e ^ 2 := by nlinarith
  have he0 : 0 ≤ e := by linarith
  nlinarith

/-- Bochner-Riesz critical summability exponent `alpha(n) = (n - 1) / (2 * n)`:
    evaluates to `1/4, 1/3, 3/8, 2/5` in dimensions `2, 3, 4, 5`, strictly increases
    with `n`, and stays strictly below `1/2`. -/
theorem bochner_riesz_critical_exponent (n : ℕ) (hn : 2 ≤ n) :
    let br (d : ℚ) := (d - 1) / (2 * d)
    br 2 = 1 / 4 ∧ br 3 = 1 / 3 ∧ br 4 = 3 / 8 ∧ br 5 = 2 / 5 ∧
    br n < br (n + 1) ∧ br n < 1 / 2 := by
  intro br
  have hn2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hden1 : (0 : ℚ) < 2 * n := by linarith
  have hden2 : (0 : ℚ) < 2 * (n + 1) := by linarith
  refine ⟨by norm_num [br], by norm_num [br], by norm_num [br], by norm_num [br], ?_, ?_⟩
  · simp only [br]
    rw [div_lt_div_iff₀ hden1 hden2]
    nlinarith
  · simp only [br]
    rw [div_lt_div_iff₀ hden1 (by norm_num : (0 : ℚ) < 2)]
    linarith

/-- Guth-Katz distinct-distances exponent `1` strictly beats Erdos's trivial `1/2`
    and Elekes-Sharir's `4/5` (`1 - 4/5 = 1/5`), with `1/2 < 4/5 < 6/7 < 1`. -/
theorem guth_katz_distinct_distances_chain :
    (1 / 2 : ℚ) < 4 / 5 ∧ (4 / 5 : ℚ) < 6 / 7 ∧ (6 / 7 : ℚ) < 1 ∧
    ((1 : ℚ) - 4 / 5 = 1 / 5) ∧ ((1 : ℚ) - 1 / 2 = 1 / 2) := by
  norm_num

/-- Besicovitch-Kakeya Minkowski dimension lower-bound gap:
    for `d >= 2`, the trivial bush bound `(d + 1) / 2` sits strictly below `d`
    with exact gap `(d - 1) / 2 > 0`, and Wolff's `(d + 2) / 2` strictly beats `(d + 1) / 2`
    by `1/2` while staying strictly below `d` for `d >= 3`. -/
theorem kakeya_dimension_bounds (d : ℕ) (hd : 3 ≤ d) :
    let dq : ℚ := d
    (dq + 1) / 2 < (dq + 2) / 2 ∧
    (dq + 2) / 2 < dq ∧
    dq - (dq + 1) / 2 = (dq - 1) / 2 := by
  intro dq
  have hd3 : (3 : ℚ) ≤ dq := by simp only [dq]; exact_mod_cast hd
  refine ⟨by linarith, by linarith, by ring⟩
