import Mathlib

/-!
# `ECDLP.R1113.H1`: Partial-Leakage Residual Search-Space Conservation

This file proves `ECDLP.R1113.H1` with zero `sorry` and only standard
axioms.

The model has natural numbers `ell` (bits leaked), `U` (residual
unknown search space), `W` (residual generic search work) and `r`
(the order of the prime-order subgroup). The input assumptions are
the residual search-space condition `2^ell * U >= r` and the work
condition `W^2 >= U`; the conclusion is the partial-leakage
work conservation `2^ell * W^2 >= r`. At `ell = 0` the same chain
collapses to the general zero-leakage floor `W^2 >= r`.
-/

namespace ECDLP.R1113

/-- `ECDLP.R1113.H1`: partial-leakage residual search-space
conservation: from `2^ell * U >= r` and `W^2 >= U` we get
`2^ell * W^2 >= r`. -/
theorem H1 (ell U W r : Nat)
    (hLeak : 2 ^ ell * U >= r)
    (hWork : W ^ 2 >= U) :
    2 ^ ell * W ^ 2 >= r := by
  have h1 : r <= 2 ^ ell * U := hLeak
  have h2 : 2 ^ ell * U <= 2 ^ ell * W ^ 2 := Nat.mul_le_mul_left (2 ^ ell) hWork
  exact Nat.le_trans h1 h2

/-- Alias of `H1` matching the reduction branch core label. -/
theorem H1_core (ell U W r : Nat)
    (hLeak : 2 ^ ell * U >= r)
    (hWork : W ^ 2 >= U) :
    2 ^ ell * W ^ 2 >= r :=
  H1 ell U W r hLeak hWork

/-- Zero-leakage corollary: at `ell = 0` the residual search space
satisfies `U >= r`, hence `W^2 >= r` (the general `Omega(sqrt(r))`
floor). -/
theorem H1_zero (r U W : Nat) (hU : r <= U) (hW : U <= W ^ 2) :
    r <= W ^ 2 :=
  Nat.le_trans hU hW

/-- Alias matching the reduction branch main label. -/
theorem main (ell U W r : Nat)
    (hLeak : 2 ^ ell * U >= r)
    (hWork : W ^ 2 >= U) :
    2 ^ ell * W ^ 2 >= r :=
  H1 ell U W r hLeak hWork

/-- Root-level compatibility alias for `ECDLP.R1113.H1`. -/
theorem ECDLP_R1113_H1 (ell U W r : Nat)
    (hLeak : 2 ^ ell * U >= r)
    (hWork : W ^ 2 >= U) :
    2 ^ ell * W ^ 2 >= r :=
  H1 ell U W r hLeak hWork

end ECDLP.R1113
