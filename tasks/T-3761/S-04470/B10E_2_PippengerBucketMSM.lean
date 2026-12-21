import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B10E_2

open Finset

/-- Pippenger's bucket triangle-sum accumulator iterating from highest bucket down to lowest:
    at each step, `run' = run + B k` and `tot' = tot + run'`, using only 2 group additions per bucket. -/
def pippengerStep {G : Type*} [AddCommGroup G] (B : ℕ → G) : ℕ → G × G
  | 0 => (0, 0)
  | n + 1 =>
    let (run, tot) := pippengerStep B n
    let run' := run + B n
    (run', tot + run')

/-- Exact correctness of Pippenger's bucket method over any `AddCommGroup G`:
    after `m` steps processing buckets `B 0, ..., B (m-1)` (ordered from highest weight `m` down
    to weight `1`), `pippengerStep B m` equals `(∑ j < m, B j, ∑ j < m, (m - j : ℤ) • B j)`. -/
theorem pippenger_bucket_correct {G : Type*} [AddCommGroup G] (B : ℕ → G) :
    ∀ m : ℕ,
      (pippengerStep B m).1 = ∑ j ∈ range m, B j ∧
      (pippengerStep B m).2 = ∑ j ∈ range m, ((m - j : ℕ) : ℤ) • B j
  | 0 => by simp [pippengerStep]
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := pippenger_bucket_correct B n
    unfold pippengerStep
    dsimp only
    constructor
    · rw [ih1, Finset.sum_range_succ]
    · rw [ih1, ih2, Finset.sum_range_succ]
      have hreidx : ∑ j ∈ range n, (((n + 1 - j : ℕ) : ℤ) • B j) =
          (∑ j ∈ range n, (((n - j : ℕ) : ℤ) • B j)) + (∑ j ∈ range n, B j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hlt : j < n := Finset.mem_range.mp hj
        have hsub : n + 1 - j = (n - j) + 1 := by omega
        rw [hsub, Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
      have hlast : (((n + 1 - n : ℕ) : ℤ) • B n) = B n := by
        have : n + 1 - n = 1 := by omega
        rw [this, Nat.cast_one, one_zsmul]
      rw [hreidx, hlast]
      abel

end B10E_2
