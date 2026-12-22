import Mathlib.Tactic

/-!
# Cuckoo Hashing, Skiplist, Lempel-Ziv Phrase Bounds, and Jackson Network

Five algorithms, compression, and queueing-network theorems:
1. Cuckoo hashing two-table occupancy conservation and load-factor ceiling < 1/2.
2. Skiplist geometric level expectation sum sum_{k=0}^{n-1} 1/2^k = 2 - 2/2^n.
3. Lempel-Ziv distinct-prefix length sum 1 + 2 + ... + m = m*(m+1)/2.
4. Open Jackson network traffic-equation flow conservation on a 2-node tandem queue.
5. Zipf rank-frequency ratio identity f(r1)/f(r2) = (r2/r1)^s.
-/

namespace J0ArithmeticCuckooSkiplistLZ77

/-- Two-table cuckoo hashing with load alpha < 1/2 per table preserves total item count. -/
theorem cuckoo_hashing_load_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n1 n2 cap : K) (hc : 0 < cap) (h1 : n1 < cap / 2) (h2 : n2 < cap / 2) :
    (n1 + n2) / cap < 1 ∧ (n1 + n2) / (2 * cap) < 1 / 2 := by
  constructor
  · rw [div_lt_one hc]; linarith
  · rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : K) < 2)]; linarith

/-- Skiplist expected node count across levels 0..n-1 equals 2 - 1/2^(n-1). -/
theorem skiplist_geometric_sum {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Finset.range n, ((1 : K) / 2) ^ k = 2 - 2 * ((1 : K) / 2) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Distinct Lempel-Ziv phrases of lengths 1, 2, ..., m cover total length m*(m+1)/2. -/
theorem lempel_ziv_phrase_length_sum (m : ℕ) :
    2 * (∑ k ∈ Finset.range m, (k + 1)) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- 2-node tandem Jackson network with feedback probability p has exact traffic solution. -/
theorem jackson_feedback_traffic_solution {K : Type*} [Field K]
    (gam p : K) (hp : 1 - p ≠ 0) :
    let lam1 := gam / (1 - p)
    let lam2 := lam1
    lam1 = gam + p * lam2 ∧ lam1 * (1 - p) = gam := by
  dsimp only
  refine ⟨?_, ?_⟩
  · field_simp [hp]; ring
  · field_simp [hp]

/-- Zipf law frequency ratio between ranks r1 and r2 scales as (r2 / r1)^s. -/
theorem zipf_rank_ratio {K : Type*} [Field K] (C r1 r2 : K) (s : ℕ)
    (hC : C ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) :
    (C / r1 ^ s) / (C / r2 ^ s) = (r2 / r1) ^ s := by
  rw [div_pow]
  field_simp [hC, pow_ne_zero s hr1, pow_ne_zero s hr2]

end J0ArithmeticCuckooSkiplistLZ77
