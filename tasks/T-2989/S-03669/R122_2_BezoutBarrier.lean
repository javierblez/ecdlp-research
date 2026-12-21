import Mathlib.Tactic.Linarith

/-!
# R122.2: Bezout Product Complexity Barrier for m-Variable Semaev Systems
An `m`-equation Semaev polynomial system with variable degree `2^(m - 2)` has
Bezout product `(2^(m - 2))^m = 2^((m - 2) * m)`, growing exponentially in `m^2`.
-/

theorem semaev_bezout_product_bound (m : ℕ) :
    (2 ^ (m - 2)) ^ m = 2 ^ ((m - 2) * m) := by
  rw [← pow_mul]
