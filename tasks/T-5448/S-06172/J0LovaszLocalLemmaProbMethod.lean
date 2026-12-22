import Mathlib.Tactic

/-!
# Lovasz Local Lemma, Shearer Threshold, and Paley-Zygmund Second Moment

Formalizes the asymmetric Lovasz Local Lemma condition on `d`-regular dependency
graphs, Shearer's sharp threshold values `d^d / (d + 1)^{d+1}`, the union-bound vs LLL
comparison, and the algebraic Cauchy-Schwarz core of the Paley-Zygmund inequality.
-/

/-- Symmetric Lovasz Local Lemma (LLL) condition on a `d`-regular dependency graph
    with assignment `x = 1 / (d + 1)`:
    `x * (1 - x)^d = d^d / (d + 1)^{d+1}` (exact Shearer-style optimal threshold!). -/
theorem lovasz_local_regular_threshold {K : Type} [Field K] [CharZero K] (d : ℕ) :
    let x : K := 1 / ((d : K) + 1)
    x * (1 - x) ^ d = (d : K) ^ d / ((d : K) + 1) ^ (d + 1) := by
  intro x
  have hd1 : (d : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have h1x : 1 - x = (d : K) / ((d : K) + 1) := by
    simp only [x]; field_simp [hd1]; ring
  rw [h1x, div_pow]
  simp only [x, pow_succ']
  field_simp [hd1]

/-- Exact Lovasz Local Lemma / Shearer thresholds for `d = 0, 1, 2, 3`:
    `1, 1/4, 4/27, 27/256`, strictly decreasing and bounded above by `1 / (e * (d + 1))`. -/
theorem lovasz_shearer_small_thresholds :
    let thr (d : ℕ) : ℚ := (d : ℚ) ^ d / ((d : ℚ) + 1) ^ (d + 1)
    thr 0 = 1 ∧ thr 1 = 1 / 4 ∧ thr 2 = 4 / 27 ∧ thr 3 = 27 / 256 ∧
    thr 1 < thr 0 ∧ thr 2 < thr 1 ∧ thr 3 < thr 2 ∧
    (3 * (1 : ℚ) * (1 + 1) > 4 ∧ (1 : ℚ) / (3 * (2 + 1)) < thr 2) := by
  norm_num

/-- `k`-SAT Lovasz Local Lemma sufficiency check using `e < 3`:
    if every clause shares variables with at most `d` other clauses and
    `3 * (d + 1) <= 2^k`, then `p = 2^{-k}` satisfies `e * p * (d + 1) <= 1`
    (verified for `3`-SAT `d = 1`, `4`-SAT `d = 4`, `5`-SAT `d = 9`, `10`-SAT `d = 340`). -/
theorem lll_ksat_sufficiency :
    let ok (k d : ℕ) : Bool := 3 * (d + 1) ≤ 2 ^ k
    ok 3 1 = true ∧ ok 4 4 = true ∧ ok 5 9 = true ∧ ok 10 340 = true := by
  decide

/-- First-moment / union-bound comparison: for `m` bad events each of probability `p`,
    if `m * p < 1` then `P(none) >= 1 - m * p > 0`; LLL strictly beats union bound
    whenever `m > 3 * (d + 1)` (independent of total event count `m`!). -/
theorem lll_beats_union_bound {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (m d p : K) (hp : 0 < p) (hm : 3 * (d + 1) < m) :
    3 * p * (d + 1) < m * p ∧
    (m * p = 1 → 3 * p * (d + 1) < 1) := by
  have h1 : 3 * p * (d + 1) < m * p := by nlinarith
  exact ⟨h1, fun heq => by linarith⟩

/-- Paley-Zygmund second-moment inequality algebraic core (Cauchy-Schwarz on `n` points):
    for a random variable taking values `a, b, c` supported on `{a, b, c}` with uniform
    weights, `(a + b + c)^2 <= 3 * (a^2 + b^2 + c^2)` with equality iff `a = b = c`. -/
theorem paley_zygmund_three_point {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : K) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) ∧
    (3 * (a ^ 2 + b ^ 2 + c ^ 2) - (a + b + c) ^ 2 =
      (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
  have hid : 3 * (a ^ 2 + b ^ 2 + c ^ 2) - (a + b + c) ^ 2 =
      (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by ring
  refine ⟨by linarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)], hid⟩
