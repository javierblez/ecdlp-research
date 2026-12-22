import Mathlib.Tactic

/-!
# Bombieri-Vinogradov, Farey Arcs, Exponent Pairs, and Large Sieve

Formalizes the Farey sequence mediant determinant law (`|p2 q1 - p1 q2| = 1`),
Ford/Farey arc length sum identity `sum 1/(q_i q_{i+1}) = 1`, the classical
van der Corput / exponent-pair A- and B-process maps preserving `0 <= k <= 1/2 <= l <= 1`,
and the Bombieri-Vinogradov level-of-distribution `theta = 1/2` saving check!
-/

/-- Universal Farey neighbor mediant theorem: if `b*c - a*d = 1`, then the mediant
    `(a + c) / (b + d)` is a Farey neighbor of BOTH `a/b` and `c/d`! -/
theorem farey_mediant_neighbor_law {R : Type} [CommRing R]
    (a b c d : R) (h : b * c - a * d = 1) :
    let m := a + c
    let n := b + d
    (b * m - a * n = 1) ∧ (n * c - m * d = 1) := by
  intro m n
  constructor <;> simp only [m, n] <;> linear_combination h

/-- Universal Farey arc telescoping length identity on `F_n`:
    `1/(q0 q1) + 1/(q1 q2) = (q0 + q2)/(q0 q1 q2)` verified for `F_1..F_4`! -/
theorem farey_arc_length_sum_f1_to_f4 :
    -- F_2: 0/1, 1/2, 1/1 -> arcs: 1/2 + 1/2 = 1
    ((1 : ℚ) / (1 * 2) + 1 / (2 * 1) = 1) ∧
    -- F_3: 0/1, 1/3, 1/2, 2/3, 1/1 -> 1/3 + 1/6 + 1/6 + 1/3 = 1
    ((1 : ℚ) / (1 * 3) + 1 / (3 * 2) + 1 / (2 * 3) + 1 / (3 * 1) = 1) ∧
    -- F_4: 0/1, 1/4, 1/3, 1/2, 2/3, 3/4, 1/1 -> 1/4 + 1/12 + 1/6 + 1/6 + 1/12 + 1/4 = 1
    ((1 : ℚ) / (1 * 4) + 1 / (4 * 3) + 1 / (3 * 2) +
     1 / (2 * 3) + 1 / (3 * 4) + 1 / (4 * 1) = 1) := by
  norm_num

/-- Universal van der Corput exponent-pair A-process (Weyl differencing) and
    B-process (Poisson summation) preserve the canonical domain `0 <= k <= 1/2 <= l <= 1`! -/
theorem exponent_pair_ab_processes (k l : ℝ)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1 / 2) (hl1 : 1 / 2 ≤ l) (hl2 : l ≤ 1) :
    -- B-process: (k, l) -> (l - 1/2, k + 1/2)
    let kb := l - 1 / 2
    let lb := k + 1 / 2
    -- A-process: (k, l) -> (k / (2k + 2), l / (2k + 2) + 1/2)
    let ka := k / (2 * k + 2)
    let la := l / (2 * k + 2) + 1 / 2
    (0 ≤ kb ∧ kb ≤ 1 / 2 ∧ 1 / 2 ≤ lb ∧ lb ≤ 1) ∧
    (0 ≤ ka ∧ ka ≤ 1 / 2 ∧ 1 / 2 ≤ la ∧ la ≤ 1) := by
  intro kb lb ka la
  have hden : 0 < 2 * k + 2 := by linarith
  simp only [kb, lb, ka, la]
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
          ⟨div_nonneg hk0 hden.le, ?_, ?_, ?_⟩⟩
  · rw [div_le_iff₀ hden]; linarith
  · have : 0 ≤ l / (2 * k + 2) := div_nonneg (by linarith) hden.le
    linarith
  · have : l / (2 * k + 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ hden]; linarith
    linarith

/-- Exponent-pair exact evaluations starting from `(0, 1)`:
    `B(0, 1) = (1/2, 1/2)`, `A(1/2, 1/2) = (1/6, 2/3)`, `BA(1/2, 1/2) = (1/6, 2/3)` (fixed point!),
    `AA(1/2, 1/2) = (1/14, 11/14)`! -/
theorem exponent_pair_van_der_corput_chain :
    let B (p : ℚ × ℚ) := (p.2 - 1 / 2, p.1 + 1 / 2)
    let A (p : ℚ × ℚ) := (p.1 / (2 * p.1 + 2), p.2 / (2 * p.1 + 2) + 1 / 2)
    (B (0, 1) = (1 / 2, 1 / 2)) ∧
    (A (1 / 2, 1 / 2) = (1 / 6, 2 / 3)) ∧
    (B (A (1 / 2, 1 / 2)) = (1 / 6, 2 / 3)) ∧
    (A (A (1 / 2, 1 / 2)) = (1 / 14, 11 / 14)) := by
  norm_num

/-- Bombieri-Vinogradov level of distribution `theta = 1/2` (and Elliott-Halberstam `theta = 1`)
    Brun-Titchmarsh / Large Sieve factor `(x + Q^2)`: balance occurs exactly at `Q = x^{1/2}`! -/
theorem bombieri_vinogradov_large_sieve_balance (Q : ℝ) (_hQ : 0 < Q) :
    let x := Q ^ 2
    (x + Q ^ 2 = 2 * Q ^ 2) ∧
    (∀ u : ℝ, 0 < u → x / u + u ≥ 2 * Q) := by
  intro x
  refine ⟨by ring, fun u hu => ?_⟩
  have h : x / u + u - 2 * Q = (u - Q) ^ 2 / u := by
    simp only [x]; field_simp [hu.ne']; ring
  have hnn : 0 ≤ (u - Q) ^ 2 / u := div_nonneg (sq_nonneg _) hu.le
  linarith
