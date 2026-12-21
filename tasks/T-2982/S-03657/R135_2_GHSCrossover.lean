import Mathlib.Tactic.Linarith

/-!
# R135.2: Prime-Field (n = 1) Weil-Descent Complexity Barrier
The Enge-Gaudry / Diem index-calculus complexity `O(q^(2 - 2/g))` beats Pollard-rho `O(q^(n/2))`
iff `4*g - 4 < n*g`. For prime fields (`n = 1`) and any curve of genus `g >= 2`,
`4*g - 4 >= g`, proving Weil descent yields NO asymptotic speedup over Pollard-rho on prime fields.
-/

theorem ghs_prime_field_barrier (g : ℕ) (hg : 2 ≤ g) :
    ¬ (4 * g - 4 < 1 * g) := by
  omega
