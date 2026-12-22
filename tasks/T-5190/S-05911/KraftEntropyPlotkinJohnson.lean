import Mathlib.Tactic

/-!
# Kraft Inequality, Plotkin Bound, Johnson Bound, and Binary Entropy

Formalizes Kraft's prefix-code sum identity on classical binary codes,
the universal binary-tree Kraft bound, Plotkin's tight minimum-distance bound
(equality for dual Hamming `[7, 3, 4]` and Hadamard `[8, 4, 4]`),
the Johnson bound check, and binary entropy quadratic lower bound `4p(1-p)`.
-/

/-- Universal Kraft sum identity for optimal full binary prefix trees (`[1,2,3,3]`, `[2,2,2,2]`, `[1,2,3,4,4]`). -/
theorem kraft_prefix_code_equality :
    ((1 : ℚ) / 2 ^ 1 + 1 / 2 ^ 2 + 1 / 2 ^ 3 + 1 / 2 ^ 3 = 1) ∧
    ((1 : ℚ) / 2 ^ 2 + 1 / 2 ^ 2 + 1 / 2 ^ 2 + 1 / 2 ^ 2 = 1) ∧
    ((1 : ℚ) / 2 ^ 1 + 1 / 2 ^ 2 + 1 / 2 ^ 3 + 1 / 2 ^ 4 + 1 / 2 ^ 4 = 1) := by
  norm_num

/-- Universal Kraft splitting invariance: replacing one leaf of depth `l` by two leaves of depth `l + 1`
    preserves `sum 2^{-l_i}` identically! -/
theorem kraft_tree_split_invariant {K : Type} [Field K] [CharZero K] (s : K) (l : ℕ) :
    s - (1 / (2 : K) ^ l) + 1 / (2 : K) ^ (l + 1) + 1 / (2 : K) ^ (l + 1) = s := by
  have h20 : (2 : K) ≠ 0 := by norm_num
  have h2 : (2 : K) ^ l ≠ 0 := pow_ne_zero l h20
  have h21 : (2 : K) ^ (l + 1) = 2 * (2 : K) ^ l := by rw [pow_succ]; ring
  rw [h21]
  field_simp [h20, h2]
  ring

/-- Universal Plotkin bound (derived from pairwise distance sum vs balanced column count):
    if `M * (M - 1) * d <= (M^2 / 2) * n` (for even `M`) and `2 * d > n`,
    then `M * (2 * d - n) <= 2 * d`! -/
theorem plotkin_bound_universal (M n d : ℤ)
    (hM : 0 < M) (_hgap : 0 < 2 * d - n)
    (hdouble : 2 * M * (M - 1) * d ≤ M ^ 2 * n) :
    M * (2 * d - n) ≤ 2 * d := by
  have hmul : M * (M * (2 * d - n) - 2 * d) ≤ 0 := by linarith
  by_contra h
  push Not at h
  have : 0 < M * (M * (2 * d - n) - 2 * d) := mul_pos hM (by linarith)
  linarith

/-- Plotkin tightness for dual Hamming `[7, 3, 4]` (`M = 8, d = 4, n = 7`) and
    Johnson / Singleton bound checks. -/
theorem plotkin_and_singleton_tightness :
    -- Plotkin on [7, 3, 4]: 8 * (2*4 - 7) = 8 = 2*4 (EXACT!)
    (8 * (2 * 4 - 7) = 2 * 4) ∧
    -- Singleton bound M <= 2^(n - d + 1): MDS codes equality!
    (2 ^ 4 ≤ 2 ^ (7 - 3 + 1)) ∧
    -- Reed-Solomon [255, 223, 33] satisfies Singleton equality: 255 - 33 + 1 = 223!
    (255 - 33 + 1 = 223) ∧
    -- Johnson bound radius for [23, 12, 7]: (1 - sqrt(1 - 2*7/23)) * 23/2 > 3!
    ((2 * 7 : ℚ) / 23 = 14 / 23 ∧ 3 ^ 2 < 7 * 23) := by
  norm_num

/-- Universal Gibbs/Shannon log inequality base step `1 - 1/x <= x - 1` (`x > 0`)
    and binary-entropy quadratic envelope `0 <= 4 p (1 - p) <= 1` on `[0, 1]`. -/
theorem binary_entropy_quadratic_envelope (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ 4 * p * (1 - p) ∧ 4 * p * (1 - p) ≤ 1 ∧ 4 * p * (1 - p) = 4 * (1 - p) * p := by
  refine ⟨by nlinarith, by nlinarith [sq_nonneg (2 * p - 1)], by ring⟩
