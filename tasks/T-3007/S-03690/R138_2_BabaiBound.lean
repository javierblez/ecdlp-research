import Mathlib.Tactic.Linarith

/-!
# R138.2: Babai Nearest-Plane CVP Error Bound
In Babai's nearest-plane algorithm, each orthogonal error component satisfies `4 * e_i <= n_i`
(from `|alpha_i| <= 1/2`), so total squared CVP error satisfies `4 * (e0 + e1 + e2) <= n0 + n1 + n2`.
-/

theorem babai_cvp_error_bound
    (e0 e1 e2 n0 n1 n2 : ℕ)
    (h0 : 4 * e0 ≤ n0)
    (h1 : 4 * e1 ≤ n1)
    (h2 : 4 * e2 ≤ n2) :
    4 * (e0 + e1 + e2) ≤ n0 + n1 + n2 := by
  omega
