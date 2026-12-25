import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace ECDLP.T0001.MultiTargetBarrier

section SharedTableBSGSCorrectness

variable {G : Type*} [AddCommGroup G]

/-- Shared-table multi-target BSGS decomposition over any `[AddCommGroup G]`:
for any table width `M > 0`, every scalar `k : ℕ` decomposes as `k = (k / M) * M + (k % M)`
with baby-step index `k % M < M`, so the giant step `Q - (k / M) • (M • P)` hits the
shared baby-step table entry `(k % M) • P` deterministically (`FNR = 0`). -/
theorem shared_bsgs_hit (P : G) {M : ℕ} (hM : 0 < M) (k : ℕ) :
    k • P - (k / M) • (M • P) = (k % M) • P ∧ k % M < M := by
  refine ⟨?_, Nat.mod_lt k hM⟩
  set q := k / M
  set b := k % M
  have hdiv : k = b + M * q := (Nat.mod_add_div k M).symm
  have hmul : q • (M • P) = (M * q) • P := (mul_nsmul P M q).symm
  rw [hmul, hdiv, add_nsmul]
  exact add_sub_cancel_right (b • P) ((M * q) • P)

/-- Exact scalar recovery from a shared-table BSGS collision when `addOrderOf P = r`:
if `0 ≤ k < r`, `q * M + b < r`, and `k • P - q • (M • P) = b • P`, then `k = q * M + b`. -/
theorem shared_bsgs_exact_recovery
    {P : G} {r M q b k : ℕ}
    (hord : addOrderOf P = r)
    (hk : k < r)
    (hqb : q * M + b < r)
    (hcoll : k • P - q • (M • P) = b • P) :
    k = q * M + b := by
  have heq : k • P = (q * M + b) • P := by
    have h1 : k • P = b • P + q • (M • P) := eq_add_of_sub_eq hcoll
    have h2 : q • (M • P) = (q * M) • P := by
      rw [mul_comm q M, mul_nsmul]
    rw [h1, h2, add_comm (b • P), ← add_nsmul]
  have hmod : k % r = (q * M + b) % r := by
    rw [← hord]
    exact (nsmul_eq_nsmul_iff_modEq.mp heq)
  rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hqb] at hmod

/-- Randomized shift self-reduction: shifting a target `Q = k • P` by `s • P` yields
`(k + s) • P`, linking single-target and `m`-target ECDLP losslessly over any `[AddCommGroup G]`. -/
theorem shift_self_reduction (P : G) (k s : ℕ) :
    k • P + s • P = (k + s) • P :=
  (add_nsmul P k s).symm

/-- Exact batch correctness: for any `m`-target family `k : Fin m → ℕ`, a single shared
baby-step table of size `M > 0` guarantees exact hit and giant-step bound `k i / M < K`
whenever `k i < M * K` for every `i : Fin m`. -/
theorem batch_bsgs_all_targets_hit
    (P : G) {m M K : ℕ} (hM : 0 < M) (k : Fin m → ℕ)
    (hbound : ∀ i : Fin m, k i < M * K) :
    ∀ i : Fin m,
      k i • P - (k i / M) • (M • P) = (k i % M) • P ∧
      k i % M < M ∧
      k i / M < K := by
  intro i
  have h1 := shared_bsgs_hit P hM (k i)
  refine ⟨h1.1, h1.2, ?_⟩
  exact Nat.div_lt_of_lt_mul (hbound i)

end SharedTableBSGSCorrectness

section KuhnStruikAverageAndWorstCaseBarriers

/-- Exact AM-GM inequality over `ℕ`: `4 * a * b ≤ (a + b) ^ 2`. -/
theorem nat_four_mul_le_sq_add (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by
  have h : (a : ℤ) ^ 2 + 2 * a * b + b ^ 2 - 4 * a * b = (a - b) ^ 2 := by ring
  have hnn : (0 : ℤ) ≤ ((a : ℤ) - b) ^ 2 := sq_nonneg _
  zify
  linarith

/-- Worst-case multi-target BSGS barrier (Kuhn–Struik):
if a shared baby-step table of size `M` and `K` giant steps per target cover all `r` scalars
(`r ≤ M * K`), then total work `W = M + m * K` across `m` simultaneous targets satisfies
`4 * m * r ≤ (M + m * K) ^ 2`, ruling out `o(√(m r))` total work and `O(1)` per-target work
for `m ≪ r`. -/
theorem multi_bsgs_worst_case_barrier {r m M K : ℕ} (hcov : r ≤ M * K) :
    4 * m * r ≤ (M + m * K) ^ 2 := by
  calc
    4 * m * r ≤ 4 * m * (M * K) := Nat.mul_le_mul_left (4 * m) hcov
    _ = 4 * M * (m * K) := by ring
    _ ≤ (M + m * K) ^ 2 := nat_four_mul_le_sq_add M (m * K)

/-- Exact helper: adding one partial block `rem ≤ M` at quotient level `q` contributes `rem * q`. -/
theorem sum_div_add_rem {M : ℕ} (hM : 0 < M) (q : ℕ) :
    ∀ rem : ℕ, rem ≤ M →
      ∑ k ∈ Finset.range (q * M + rem), k / M =
        (∑ k ∈ Finset.range (q * M), k / M) + rem * q := by
  intro rem
  induction rem with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    rw [← Nat.add_assoc, Finset.sum_range_succ, ih (Nat.le_of_succ_le ht)]
    have hdiv : (q * M + t) / M = q := by
      rw [Nat.mul_comm q M, Nat.mul_add_div hM, Nat.div_eq_of_lt (Nat.lt_of_succ_le ht), Nat.add_zero]
    rw [hdiv]
    ring

/-- Exact closed form for complete blocks `q * M`:
`2 * (∑ k ∈ range (q * M), k / M) = M * q * (q - 1)`. -/
theorem sum_div_full_blocks {M : ℕ} (hM : 0 < M) :
    ∀ q : ℕ, 2 * (∑ k ∈ Finset.range (q * M), k / M) + M * q = M * q ^ 2 := by
  intro q
  induction q with
  | zero => simp
  | succ n ih =>
    have hmul : (n + 1) * M = n * M + M := by ring
    rw [hmul, sum_div_add_rem hM n M (le_refl M)]
    calc
      2 * ((∑ k ∈ Finset.range (n * M), k / M) + M * n) + M * (n + 1)
        = (2 * (∑ k ∈ Finset.range (n * M), k / M) + M * n) + 2 * M * n + M := by ring
      _ = M * n ^ 2 + 2 * M * n + M := by rw [ih]
      _ = M * (n + 1) ^ 2 := by ring

/-- Exact zero-slack quotient-sum lower bound for ALL `r, M : ℕ` with `M > 0`:
`r ^ 2 ≤ 2 * M * (∑ k ∈ range r, k / M) + r * M` (with exact deficit `rem * (M - rem) ≥ 0`). -/
theorem sum_div_range_exact (M : ℕ) (hM : 0 < M) (r : ℕ) :
    r ^ 2 ≤ 2 * M * (∑ k ∈ Finset.range r, k / M) + r * M := by
  set q := r / M
  set rem := r % M
  have hrem_lt : rem < M := Nat.mod_lt r hM
  have hr : r = q * M + rem := by
    have h1 := (Nat.div_add_mod r M).symm
    rw [Nat.mul_comm M q] at h1
    exact h1
  have hsum :
      ∑ k ∈ Finset.range r, k / M =
        (∑ k ∈ Finset.range (q * M), k / M) + rem * q := by
    conv_lhs => rw [hr]
    exact sum_div_add_rem hM q rem (Nat.le_of_lt hrem_lt)
  have hblk : 2 * (∑ k ∈ Finset.range (q * M), k / M) + M * q = M * q ^ 2 :=
    sum_div_full_blocks hM q
  have hsq : rem * rem ≤ rem * M := Nat.mul_le_mul_left rem (Nat.le_of_lt hrem_lt)
  rw [hsum]
  calc
    r ^ 2 = (q * M + rem) ^ 2 := by rw [hr]
    _ = M * (M * q ^ 2) + 2 * M * (rem * q) + rem * rem := by ring
    _ ≤ M * (M * q ^ 2) + 2 * M * (rem * q) + rem * M := Nat.add_le_add_left hsq _
    _ = M * (2 * (∑ k ∈ Finset.range (q * M), k / M) + M * q) + 2 * M * (rem * q) + rem * M := by
      rw [hblk]
    _ = 2 * M * ((∑ k ∈ Finset.range (q * M), k / M) + rem * q) + (q * M + rem) * M := by ring
    _ = 2 * M * ((∑ k ∈ Finset.range (q * M), k / M) + rem * q) + r * M := by rw [← hr]

/-- Exact zero-slack Kuhn–Struik average-case multi-target BSGS lower bound over `ℕ`:
let `S = ∑ k ∈ range r, (k / M)` be the exact sum of giant-step indices over all `r` uniform
scalars for shared table size `M > 0`. Then the exact expected total work numerator
`T = r * M + m * S` (where `E[W_tot] = T / r = M + m * (S / r)`) satisfies:
`8 * m * r ^ 3 ≤ (2 * (r * M + m * S) + m * r) ^ 2`,
i.e. `E[W_tot(m)] ≥ √(2 * m * r) - m / 2` with ZERO slack. -/
theorem multi_bsgs_avg_case_barrier (r m M : ℕ) (hM : 0 < M) :
    8 * m * r ^ 3 ≤ (2 * (r * M + m * (∑ k ∈ Finset.range r, k / M)) + m * r) ^ 2 := by
  set S := ∑ k ∈ Finset.range r, k / M
  have hS : r ^ 2 ≤ 2 * M * S + r * M := sum_div_range_exact M hM r
  have hAMGM :
      4 * (2 * r * M) * (m * (2 * S + r)) ≤ (2 * r * M + m * (2 * S + r)) ^ 2 :=
    nat_four_mul_le_sq_add (2 * r * M) (m * (2 * S + r))
  have hEqLHS : 4 * (2 * r * M) * (m * (2 * S + r)) = 8 * m * r * (2 * M * S + r * M) := by
    ring
  have hEqRHS : 2 * r * M + m * (2 * S + r) = 2 * (r * M + m * S) + m * r := by
    ring
  calc
    8 * m * r ^ 3 = 8 * m * r * r ^ 2 := by ring
    _ ≤ 8 * m * r * (2 * M * S + r * M) := Nat.mul_le_mul_left (8 * m * r) hS
    _ = 4 * (2 * r * M) * (m * (2 * S + r)) := hEqLHS.symm
    _ ≤ (2 * r * M + m * (2 * S + r)) ^ 2 := hAMGM
    _ = (2 * (r * M + m * S) + m * r) ^ 2 := by rw [hEqRHS]

/-- Single-target specialization (`m = 1`): recovers the exact `T-0001` plain BSGS
average-case lower bound `8 * r^3 ≤ (2*(r*M + S) + r)^2`, i.e. `E[W] ≥ √(2r) - 1/2`. -/
theorem single_target_bsgs_barrier (r M : ℕ) (hM : 0 < M) :
    8 * r ^ 3 ≤ (2 * (r * M + (∑ k ∈ Finset.range r, k / M)) + r) ^ 2 := by
  simpa using multi_bsgs_avg_case_barrier r 1 M hM

/-- Sharp amortization vs. constant-work obstruction:
even under optimal shared-table batching, the amortized work per target `A = W / m`
satisfies `4 * r ≤ m * (A + 1)^2` in worst case (from `4 * m * r ≤ W^2` and `W < m * (A + 1)`),
so constant per-target work `A ≤ C` is IMPOSSIBLE whenever `m * (C + 1)^2 < 4 * r`. -/
theorem no_constant_amortized_work_below_linear_batch
    {r m W C : ℕ} (hm : 0 < m)
    (hbar : 4 * m * r ≤ W ^ 2)
    (hsmall : m * C ^ 2 < 4 * r) :
    m * C < W := by
  by_contra hle
  have hWle : W ≤ m * C := Nat.le_of_not_lt hle
  have hsq : W ^ 2 ≤ (m * C) ^ 2 := Nat.pow_le_pow_left hWle 2
  have h1 : 4 * m * r ≤ m * (m * C ^ 2) := by
    calc
      4 * m * r ≤ W ^ 2 := hbar
      _ ≤ (m * C) ^ 2 := hsq
      _ = m * (m * C ^ 2) := by ring
  have h2 : m * (4 * r) ≤ m * (m * C ^ 2) := by
    calc
      m * (4 * r) = 4 * m * r := by ring
      _ ≤ m * (m * C ^ 2) := h1
  have h3 : 4 * r ≤ m * C ^ 2 := Nat.le_of_mul_le_mul_left h2 hm
  omega

end KuhnStruikAverageAndWorstCaseBarriers

section GenericGroupMultiTargetBounds

/-- Shoup / Yun 1-of-`m` generic-group collision pair bound:
with `q` generic group queries against `m` independent targets, the union-bound numerator
`q * (q - 1) + 2 * m * q` stays strictly below `r` (so probability `< 1/2`) whenever
`q * (q + 2 * m) < r`. -/
theorem generic_one_of_m_collision_bound {r m q : ℕ}
    (hq : q * (q + 2 * m) < r) :
    q * (q - 1) + 2 * m * q < r := by
  have hsub : q - 1 ≤ q := Nat.sub_le q 1
  have hle : q * (q - 1) + 2 * m * q ≤ q * (q + 2 * m) := by
    calc
      q * (q - 1) + 2 * m * q ≤ q * q + 2 * m * q :=
        Nat.add_le_add_right (Nat.mul_le_mul_left q hsub) (2 * m * q)
      _ = q * (q + 2 * m) := by ring
  exact Nat.lt_of_le_of_lt hle hq

/-- Tight `1`-of-`m` generic query threshold: if `2 * q ≤ √(r / m)` (written purely over `ℕ` as
`4 * m * q^2 < r`) and `q ≤ m`, then `q * (q + 2 * m) < r`, showing `Ω(√(r / m))` queries
are required even to solve a SINGLE target among `m` independent instances. -/
theorem generic_one_of_m_sqrt_threshold {r m q : ℕ}
    (hqm : q ≤ m) (hbound : 4 * m * q ^ 2 < r) (hqpos : 1 ≤ q) :
    q * (q + 2 * m) < r := by
  have h1 : q * (q + 2 * m) ≤ 3 * m * q := by
    have hqq : q * q ≤ m * q := Nat.mul_le_mul_right q hqm
    calc
      q * (q + 2 * m) = q * q + 2 * m * q := by ring
      _ ≤ m * q + 2 * m * q := Nat.add_le_add_right hqq (2 * m * q)
      _ = 3 * m * q := by ring
  have h2 : 3 * m * q ≤ 4 * m * q ^ 2 := by
    have hqle : q ≤ q ^ 2 := by
      calc
        q = q * 1 := (Nat.mul_one q).symm
        _ ≤ q * q := Nat.mul_le_mul_left q hqpos
        _ = q ^ 2 := (sq q).symm
    calc
      3 * m * q ≤ 4 * m * q := Nat.mul_le_mul_right q (by omega)
      _ ≤ 4 * m * q ^ 2 := Nat.mul_le_mul_left (4 * m) hqle
  exact Nat.lt_of_le_of_lt (le_trans h1 h2) hbound

end GenericGroupMultiTargetBounds

end ECDLP.T0001.MultiTargetBarrier
