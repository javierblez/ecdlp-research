import Mathlib.Tactic.Linarith

/-!
# R147.3: Negation-Map Equivalence-Class State-Space Halving
For any group order `n`, the quotient state space size `n / 2` satisfies
`2 * (n / 2) <= n`.
-/

theorem negation_state_space_halving (n : ℕ) :
    2 * (n / 2) ≤ n := by
  omega
