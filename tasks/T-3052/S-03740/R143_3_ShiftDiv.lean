import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R143.3: Coppersmith Shift-Polynomial Divisibility
If `N ∣ fx`, then every degree-2 Coppersmith shift `N * j * fx` and `fx^2`
is divisible by `N^2`.
-/

theorem coppersmith_shift_divisibility (N j fx : ℤ) (h : N ∣ fx) :
    (N ^ 2 ∣ N * j * fx) ∧ (N ^ 2 ∣ fx ^ 2) := by
  rcases h with ⟨k, hk⟩
  constructor
  · refine ⟨j * k, ?_⟩
    rw [hk]
    ring
  · refine ⟨k ^ 2, ?_⟩
    rw [hk]
    ring
