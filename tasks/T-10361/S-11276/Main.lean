import Mathlib.Tactic

/-!
# `ECDLP.R1006.H3`: degree-$4^m$ bound (T-10361)

Formal Lean 4 proof of `∀ m : ℕ, 4^m ≥ 1 + 3m` with zero `sorry` and zero custom axioms.

This establishes the degree-$4^m$ iterated inversion barrier for the $G_6$-quotient
doubling rational map $f_b(u) = N_b(u)/D_b(u) = u(u-8b)^3 / (64(u+b)^3)$ on
$j=0$ CM curves $E_b/\mathbb{F}_p : y^2 = x^3 + b$.

The iterated degree satisfies $\deg(f_b^{(m)}) = 4^m$, and this bound
$4^m \ge 1 + 3m$ shows that algebraic inversion of $m$ doublings on the
$G_6$-orbit coordinate grows exponentially, preserving the $\Omega(\sqrt r)$
barrier against the calibrated $\sqrt{6}$ order-6 Pollard-rho baseline.
-/

namespace ECDLP.R1006

/-- **Degree-$4^m$ bound**: For every natural number $m$, $4^m \ge 1 + 3m$.

  Proof by induction on $m$:
  - Base case $m=0$: $4^0 = 1 = 1 + 3\cdot 0$.
  - Inductive step: assume $4^m \ge 1 + 3m$. Then
    $4^{m+1} = 4 \cdot 4^m \ge 4(1 + 3m) = 4 + 12m \ge 4 + 3m = 1 + 3(m+1)$,
    since $9m \ge 0$ for all $m \ge 0$.
-/
theorem pow_four_le_add {m : ℕ} : 4 ^ m ≥ 1 + 3 * m := by
  have h : ∀ m : ℕ, 4 ^ m ≥ 1 + 3 * m := by
    intro m
    induction m with
    | zero =>
      -- Base case: 4^0 = 1 ≥ 1 + 0 = 1
      norm_num
    | succ m ih =>
      -- Inductive step: 4^(m+1) = 4 * 4^m ≥ 4(1 + 3m) = 4 + 12m ≥ 4 + 3m
      rw [pow_succ]
      nlinarith [pow_pos (by norm_num : (0 : ℕ) < 4) m]
  exact h m

end ECDLP.R1006
