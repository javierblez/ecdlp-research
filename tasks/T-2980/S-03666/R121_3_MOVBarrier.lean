import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R121.3: Supersingular j = 0 Embedding-Degree k = 2 Divisibility
For any integer `p`, `(p + 1) ∣ (p ^ 2 - 1)`. Thus every supersingular j = 0 curve
(where `#E(F_p) = p + 1` for `p ≡ 2 (mod 3)`) has MOV embedding degree `k <= 2`.
-/

theorem mov_supersingular_k2_div (p : ℤ) :
    (p + 1) ∣ (p ^ 2 - 1) := by
  refine ⟨p - 1, ?_⟩
  ring
