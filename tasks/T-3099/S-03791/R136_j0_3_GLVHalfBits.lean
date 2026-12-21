import Mathlib.Tactic.Linarith

/-!
# R136_j0.3: GLV 2D Norm-Halving Bound k1^2 + k2^2 <= 2 * B^2
Whenever both GLV components satisfy `-B <= k1 <= B` and `-B <= k2 <= B`,
their squared Euclidean norm satisfies `k1^2 + k2^2 <= 2 * B^2`.
-/

theorem glv_norm_halving_bound (k1 k2 B : ℤ)
    (h : -B ≤ k1 ∧ k1 ≤ B ∧ -B ≤ k2 ∧ k2 ≤ B) :
    k1 ^ 2 + k2 ^ 2 ≤ 2 * B ^ 2 := by
  rcases h with ⟨h1l, h1u, h2l, h2u⟩
  nlinarith
