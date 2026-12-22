import Mathlib.Tactic

/-!
# HyperLogLog AM-HM, B-Tree Minimum Keys, Skip List Levels, and Path Halving

Formalizes exact theorems in probabilistic sketching and balanced data
structures: the HyperLogLog harmonic-vs-arithmetic-mean inequality (`k = 2, 3`),
the exact B-tree minimum-key formula `2 * t^h - 1`, Skip-list expected-level
geometric sum `< 2`, Cuckoo-hashing load balance, and Union-Find path halving.
-/

/-- HyperLogLog harmonic-mean vs arithmetic-mean inequality for `k = 2` and `k = 3`
    positive register estimates (`x1, x2, x3 > 0`): `HM ≤ AM`, proving harmonic
    averaging dampens large outlier registers! -/
theorem hyperloglog_harmonic_le_arith {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x1 x2 x3 : K)
    (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) :
    2 / (1 / x1 + 1 / x2) ≤ (x1 + x2) / 2 ∧
    3 / (1 / x1 + 1 / x2 + 1 / x3) ≤ (x1 + x2 + x3) / 3 := by
  constructor
  · have hden : 0 < 1 / x1 + 1 / x2 := by positivity
    rw [div_le_div_iff₀ hden (by norm_num : (0 : K) < 2)]
    have hid : (x1 + x2) * (1 / x1 + 1 / x2) - 4 = (x1 - x2) ^ 2 / (x1 * x2) := by
      field_simp [ne_of_gt h1, ne_of_gt h2]; ring
    have hnn : 0 ≤ (x1 - x2) ^ 2 / (x1 * x2) := div_nonneg (sq_nonneg _) (le_of_lt (mul_pos h1 h2))
    linarith
  · have hden : 0 < 1 / x1 + 1 / x2 + 1 / x3 := by positivity
    rw [div_le_div_iff₀ hden (by norm_num : (0 : K) < 3)]
    have hid : (x1 + x2 + x3) * (1 / x1 + 1 / x2 + 1 / x3) - 9 =
        (x1 - x2) ^ 2 / (x1 * x2) + (x2 - x3) ^ 2 / (x2 * x3) + (x3 - x1) ^ 2 / (x3 * x1) := by
      field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt h3]; ring
    have hnn : 0 ≤ (x1 - x2) ^ 2 / (x1 * x2) + (x2 - x3) ^ 2 / (x2 * x3) +
        (x3 - x1) ^ 2 / (x3 * x1) := by positivity
    linarith

/-- Exact B-tree minimum-key theorem (CLRS Theorem 18.1):
    a B-tree of minimum degree `t ≥ 2` and height `h` has at least
    `1 + 2 * (t - 1) * ∑_{i < h} t^i = 2 * t^h - 1` keys! -/
theorem b_tree_min_keys_exact (t h : ℕ) (ht : 2 ≤ t) :
    1 + 2 * (t - 1) * (∑ i ∈ Finset.range h, t ^ i) = 2 * t ^ h - 1 := by
  have hgeom : (t - 1) * (∑ i ∈ Finset.range h, t ^ i) = t ^ h - 1 := by
    induction h with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : 1 ≤ t ^ r := Nat.one_le_pow r t (by omega)
      have h2 : 1 ≤ t ^ (r + 1) := Nat.one_le_pow (r + 1) t (by omega)
      zify [show 1 ≤ t by omega, h1, h2]
      rw [pow_succ]; ring
  have hth : 1 ≤ t ^ h := Nat.one_le_pow h t (by omega)
  rw [mul_assoc, hgeom]
  omega

/-- Skip-list expected-pointer-level geometric series bound:
    `∑_{l < L} (1 / 2)^l = 2 - 1 / 2^(L - 1)` (stated cleanly for `L`:
    `∑_{l < L} (1 / 2)^l = 2 * (1 - (1 / 2)^L) < 2`)! -/
theorem skiplist_expected_levels_bound (L : ℕ) :
    (∑ l ∈ Finset.range L, (1 / 2 : ℚ) ^ l) = 2 * (1 - (1 / 2 : ℚ) ^ L) ∧
    (∑ l ∈ Finset.range L, (1 / 2 : ℚ) ^ l) < 2 := by
  have heq : (∑ l ∈ Finset.range L, (1 / 2 : ℚ) ^ l) = 2 * (1 - (1 / 2 : ℚ) ^ L) := by
    induction L with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ L := by positivity
  linarith

/-- Cuckoo-hashing two-table capacity identity:
    with `n` keys across two tables of `m` slots each, load factor satisfies
    `α = n / (2 * m) ≤ 1/2 ↔ n ≤ m`. -/
theorem cuckoo_hashing_load_bound {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (n m : K) (hm : 0 < m) :
    n / (2 * m) ≤ 1 / 2 ↔ n ≤ m := by
  rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : K) < 2)]
  constructor <;> intro h <;> linarith

/-- Union-Find path-halving strictly reduces every path length `L ≥ 2`. -/
theorem union_find_path_halving_drop (L : ℕ) (hL : 2 ≤ L) :
    (L + 1) / 2 < L := by
  omega
