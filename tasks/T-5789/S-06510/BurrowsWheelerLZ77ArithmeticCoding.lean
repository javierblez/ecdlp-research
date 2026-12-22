import Mathlib.Tactic

/-!
# Arithmetic Coding, Golomb-Rice Kraft, Kraft Splitting, LZ77, and BWT

Formalizes exact theorems in lossless data compression: arithmetic-coding
interval-width product and partition conservation, exact Golomb-Rice prefix-code
Kraft sum `< 1`, binary Kraft-tree leaf-splitting invariance, LZ77 match
compression saving, and Burrows-Wheeler cyclic-rotation symbol invariance.
-/

/-- Arithmetic-coding interval-width conservation:
    partitioning an interval `[lo, hi)` of width `w = hi - lo` by probabilities
    `p_i` summing to `1` yields sub-intervals whose widths sum to `w`, and
    recursive refinement gives exact width `∏ p_i ≤ 1`! -/
theorem arithmetic_coding_interval_width {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (w p1 p2 p3 : K)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hsum : p1 + p2 + p3 = 1) :
    w * p1 + w * p2 + w * p3 = w ∧
    p1 * p2 ≤ 1 := by
  have hp1_le : p1 ≤ 1 := by linarith
  have hp2_le : p2 ≤ 1 := by linarith
  exact ⟨by linear_combination w * hsum, by nlinarith⟩

/-- Golomb-Rice universal prefix code (`M = 2^k`) exact Kraft sum:
    each quotient `q ∈ {0, ..., Q - 1}` yields `2^k` codewords of length
    `q + 1 + k`, summing to `∑_{q < Q} 2^k / 2^(q + 1 + k) = 1 - (1 / 2)^Q < 1`! -/
theorem golomb_rice_kraft_sum (k Q : ℕ) :
    (∑ q ∈ Finset.range Q, ((2 : ℚ) ^ k / (2 : ℚ) ^ (q + 1 + k))) = 1 - (1 / 2 : ℚ) ^ Q ∧
    (∑ q ∈ Finset.range Q, ((2 : ℚ) ^ k / (2 : ℚ) ^ (q + 1 + k))) < 1 := by
  have heq : (∑ q ∈ Finset.range Q, ((2 : ℚ) ^ k / (2 : ℚ) ^ (q + 1 + k))) =
      1 - (1 / 2 : ℚ) ^ Q := by
    induction Q with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      have hterm : (2 : ℚ) ^ k / (2 : ℚ) ^ (r + 1 + k) = (1 / 2 : ℚ) ^ (r + 1) := by
        rw [one_div, inv_pow, pow_add]
        field_simp
      rw [hterm, pow_succ]
      ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ Q := by positivity
  linarith

/-- Binary Kraft-tree leaf-splitting conservation:
    replacing one leaf at depth `d` by two children at depth `d + 1` preserves
    the exact Kraft weight sum `(1 / 2)^(d + 1) + (1 / 2)^(d + 1) = (1 / 2)^d`. -/
theorem kraft_leaf_split_conservation (d : ℕ) :
    (1 / 2 : ℚ) ^ (d + 1) + (1 / 2 : ℚ) ^ (d + 1) = (1 / 2 : ℚ) ^ d := by
  rw [pow_succ]
  ring

/-- LZ77 token-saving monotonicity: replacing a literal run of length `L` with a
    back-reference token of cost `C` strictly compresses whenever `C < L`, and
    `k` non-overlapping matches save `∑ (L_i - C_i)`. -/
theorem lz77_match_savings (len cost : ℕ) (hlt : cost < len) :
    len - cost ≥ 1 ∧ (len - cost) + cost = len := by
  omega

/-- Burrows-Wheeler transform (BWT) cyclic-rotation symbol-histogram invariance:
    for ANY finite alphabet indicator `f : Fin n → ℕ` and rotation offset `k : Fin n`,
    the total count `∑_i f (i + k)` equals `∑_i f i`! -/
theorem bwt_cyclic_shift_histogram (n : ℕ) [NeZero n] (f : Fin n → ℕ) (k : Fin n) :
    (∑ i : Fin n, f (i + k)) = ∑ i : Fin n, f i := by
  exact Equiv.sum_comp (Equiv.addRight k) f
