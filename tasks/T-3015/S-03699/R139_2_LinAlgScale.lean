import Mathlib.Tactic.Ring

/-!
# R139.2: Sparse Linear-Algebra Quadratic Scaling Barrier in Index Calculus
Doubling the factor-base size `B` to `2 * B` quadruples sparse Wiedemann / Block-Lanczos
linear-algebra cost `w * B^2`, enforcing the upper cap `B <= O(r^(1/4))` to beat Pollard-rho.
-/

theorem index_calc_linalg_quad_scale (w B : ℕ) :
    w * (2 * B) ^ 2 = 4 * (w * B ^ 2) := by
  ring
