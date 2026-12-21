import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R150.2: Embedding-Degree Extension Divisibility Monotonicity
If `r ∣ (p ^ k - 1)` in `ℤ`, then `r ∣ (p ^ (k * m) - 1)` for every `m : ℕ`.
-/

theorem embedding_degree_divides (r p : ℤ) (k m : ℕ)
    (h : r ∣ p ^ k - 1) :
    r ∣ p ^ (k * m) - 1 := by
  induction m with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ j ih =>
    rcases ih with ⟨a, ha⟩
    rcases h with ⟨b, hb⟩
    refine ⟨a * p ^ k + b, ?_⟩
    have hmul : k * (j + 1) = k * j + k := by ring
    rw [hmul, pow_add]
    calc p ^ (k * j) * p ^ k - 1
        = (p ^ (k * j) - 1) * p ^ k + (p ^ k - 1) := by ring
      _ = (r * a) * p ^ k + (r * b) := by rw [ha, hb]
      _ = r * (a * p ^ k + b) := by ring
