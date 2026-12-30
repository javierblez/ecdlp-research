import Mathlib.Tactic

/-!
# `ECDLP.R1006.H3`: degree-$4^m$ bound (T-10361)

Formal Lean 4 proof that for every natural number $m$,
$$4^m \ge 1 + 3m,$$
with zero `sorry` and no custom axioms.

This is the degree lower bound used for the iterated $G_6$-quotient doubling
rational map $f_b(u) = u(u-8b)^3 / (64(u+b)^3)$ on the $j=0$ curve
$E_b/\mathbb{F}_p : y^2 = x^3 + b$: since $\deg f_b = 4$, its $m$-th iterate
has algebraic degree $4^m \ge 1+3m$.
-/

namespace ECDLP.R1006

/-- For every natural number $m$, $4^m \ge 1 + 3m$. -/
theorem pow_four_ge_linear (m : ℕ) : 4 ^ m ≥ 1 + 3 * m := by
  induction m with
  | zero =>
      norm_num
  | succ m ih =>
      rw [pow_succ]
      nlinarith [pow_pos (by norm_num : (0 : ℕ) < 4) m]

/-- `ECDLP.R1006.H3` in universally quantified proposition form. -/
theorem H3 : ∀ m : ℕ, 4 ^ m ≥ 1 + 3 * m := by
  intro m
  exact pow_four_ge_linear m

end ECDLP.R1006
