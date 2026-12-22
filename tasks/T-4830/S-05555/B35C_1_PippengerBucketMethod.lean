import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B35C_1

open Finset

/-- Pippenger `O(B)` top-down running-sum bucket accumulator: processes `T(B-1), T(B-2), ..., T(0)`
    using ONLY group additions (`2*B` adds, ZERO scalar multiplications!). -/
def pippengerStep {G : Type*} [AddCommGroup G] (T : ℕ → G) : ℕ → G × G
  | 0 => (0, 0)
  | n + 1 =>
    -- processes bucket n (index 0..n-1? Better: prepend T n at top so bucket 0..n weighted 1..n+1!):
    -- If we have (run, tot) for T(0..n-1) with weights 1..n? No:
    -- Let's process from highest index down via a shifted function `fun i => T (i + 1)`:
    -- Actually, standard recursive loop on `f : ℕ → G` for `n` buckets `f 0, ..., f (n-1)`
    -- where `f 0` has weight `1` and `f (n-1)` has weight `n`:
    -- Start from `f (n-1)` down to `f 0`:
    -- If we know `(run, tot)` for `f 1, ..., f (n-1)` with weights `1, ..., n-1`:
    -- Wait: adding `f 0` at the end adds `run + f 0` to `tot`, increasing EVERY previous weight by +1!!
    -- YES!! If `pippengerStep (fun i => T (i + 1)) n = (run_hi, tot_hi)` has weights `1..n` on `T(1)..T(n)`,
    -- then adding `run_new = run_hi + T 0` to `tot_hi` gives weight `1` to `T 0` and weights `2..n+1` to `T(1)..T(n)`!!
    let (run_hi, tot_hi) := pippengerStep (fun i => T (i + 1)) n
    let run_new := run_hi + T 0
    (run_new, tot_hi + run_new)

/-- Pippenger's Bucket Running-Sum MSM Loop Invariant & Weighted-Sum Exactness Theorem over ANY
    `AddCommGroup G` and arbitrary bucket count `B : ℕ`. -/
theorem pippenger_bucket_running_sum_exact {G : Type*} [AddCommGroup G] :
    ∀ (B : ℕ) (T : ℕ → G),
      (pippengerStep T B).1 = ∑ b ∈ Finset.range B, T b ∧
      (pippengerStep T B).2 = ∑ b ∈ Finset.range B, ((b + 1 : ℕ) : ℤ) • T b := by
  intro B
  induction B with
  | zero =>
    intro T
    simp [pippengerStep]
  | succ n ih =>
    intro T
    have hrec := ih (fun i => T (i + 1))
    unfold pippengerStep
    dsimp only
    rw [hrec.1, hrec.2]
    have hrun : (∑ b ∈ Finset.range n, T (b + 1)) + T 0 = ∑ b ∈ Finset.range (n + 1), T b := by
      rw [Finset.sum_range_succ', add_comm]
    refine ⟨hrun, ?_⟩
    rw [Finset.sum_range_succ' (fun b => ((b + 1 : ℕ) : ℤ) • T b) n]
    have hsplit : ∑ x ∈ Finset.range n, ((x + 1 + 1 : ℕ) : ℤ) • T (x + 1) =
        (∑ x ∈ Finset.range n, ((x + 1 : ℕ) : ℤ) • T (x + 1)) +
        (∑ x ∈ Finset.range n, T (x + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hcast : ((x + 1 + 1 : ℕ) : ℤ) = ((x + 1 : ℕ) : ℤ) + (1 : ℤ) := by omega
      rw [hcast, add_zsmul, one_zsmul]
    rw [hsplit]
    have h0 : ((0 + 1 : ℕ) : ℤ) • T 0 = T 0 := by
      have : ((0 + 1 : ℕ) : ℤ) = 1 := rfl
      rw [this, one_zsmul]
    rw [h0]
    abel

end B35C_1
